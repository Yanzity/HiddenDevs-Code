```lua
-- builds the world around the players while the game runs.
-- StreamingEnabled only sends clients what already exists on the server, it never creates land. So the server has to
-- stay ahead of the players and build every chunk before somebody flies into it.
--
-- How it fits together:
--   1. refreshQueue looks at where players are and where they are heading, and sorts the missing chunks by distance
--   2. sendToWorkers gives the slow part (working out heights) to parallel Actors
--   3. the loop in start builds one chunk at a time, and gives the frame back whenever its time is used up
-- Terrain stays once it is built because it is cheap to keep. Props are thousands of parts, so they get removed again
-- when everyone has left. The seed always gives the same props, so nobody can tell they were ever gone.

local Players = game:GetService("Players")
local RunService = game:GetService("RunService")

local Config = require(script.Parent.WorldConfig)
local Noise = require(script.Parent.Noise)
local TerrainBuilder = require(script.Parent.TerrainBuilder)
local WorldBuilder = require(script.Parent.WorldBuilder)
local WorldGenerator = require(script.Parent.WorldGenerator)

local Runtime = Config.Runtime
local CHUNK_SIZE = Config.ChunkSize
local HALF_WORLD = Config.WorldSize / 2 / CHUNK_SIZE -- in chunks, the world is centered on 0,0 so it runs from -HALF to HALF

local PROP_DELAY = 200 -- props count as this many studs further away, ground matters more than the trees on it
local MAX_PENDING = 12 -- heights in progress or waiting, more would pile up faster than the main thread can write them
local SCAN_INTERVAL = 0.3
local IDLE_SCAN_INTERVAL = 0.1 -- with nothing left to build we can afford to look more often
local FULL_SCAN_INTERVAL = 2

type Job = {
	priority: number, -- studs to the nearest player, lowest gets built first
	cx: number,
	cz: number,
	key: number,
	kind: "terrain" | "props",
}
type ChunkBox = { minX: number, minZ: number, maxX: number, maxZ: number }
type Worker = { actor: Actor, ready: boolean, pending: number }
type CachedHeights = { heights: buffer, lastUsed: number }

local ChunkManager = {}

-- both are filled in by start, making the world takes seconds and requiring a module should not freeze the server
local world: any = nil
local propsFolder: Instance = nil

local terrainDone: { [number]: boolean } = {} -- never cleared, terrain stays for the whole session
local propsLoaded: { [number]: Instance } = {} -- holds the folder itself, so unloading does not have to search for it
-- chunks that were saved into the place in Studio, building those again would be wasted work
-- min is bigger than max here on purpose: no chunk fits inside, so nothing counts as baked until start says so
local bakedTerrain: ChunkBox = { minX = 1, minZ = 1, maxX = 0, maxZ = 0 }
local bakedProps: ChunkBox = bakedTerrain

local queue: { Job } = {}
local queueIndex = 1 -- moving an index is free, table.remove(queue, 1) would shift thousands of jobs every time
local unloads: { number } = {} -- keys of prop chunks that everyone has left behind

local workers: { Worker } = {}
local workersReady = 0
local pendingCount = 0
local sentToWorker: { [number]: boolean } = {} -- so two workers never calculate the same chunk
local workerHeights: { [number]: buffer } = {} -- finished by a worker, waiting for the main thread to write them
local workerHeightsCount = 0 -- counted by hand because # does not work on a table with gaps

-- only for tuning: worst is the longest we ever held a frame, peak is the same but since the last publish
local stats = { terrain = 0, props = 0, unloaded = 0, busy = 0, worst = 0, peak = 0 }
ChunkManager.stats = stats

-- packs both coordinates into one number. A Vector2 or string key would allocate, and scan needs thousands of these
local function chunkKey(cx: number, cz: number): number
	return (cz + 32768) * 65536 + (cx + 32768) -- the offset makes negative chunks positive, otherwise two chunks could share a key
end

-- the reverse of chunkKey, for when only the key was stored
local function chunkFromKey(key: number): (number, number)
	return key % 65536 - 32768, key // 65536 - 32768
end

-- baked areas are always rectangles, so two corners are enough and no list of chunks is needed
local function isInside(box: ChunkBox, cx: number, cz: number): boolean
	return cx >= box.minX and cx <= box.maxX and cz >= box.minZ and cz <= box.maxZ
end

-- distance to the closest edge of a chunk, not its middle. Standing inside a chunk has to count as 0
local function distanceToChunk(point: Vector3, cx: number, cz: number): number
	local nearestX = math.clamp(point.X, cx * CHUNK_SIZE, (cx + 1) * CHUNK_SIZE)
	local nearestZ = math.clamp(point.Z, cz * CHUNK_SIZE, (cz + 1) * CHUNK_SIZE)
	return math.sqrt((point.X - nearestX) ^ 2 + (point.Z - nearestZ) ^ 2)
end

-- Frame time. Everything heavy calls slice, which yields once the current budget is used up, so building never shows
-- up as a lag spike. If the server is running smoothly the budget may grow, and one slow frame takes that back.
local budget = Runtime.FrameBudget
local sliceStart = os.clock()
local spare = 1 -- multiplies the budget, only goes above 1 while frames arrive on time
local averageFrame = 1 / 60
local shortestFrame, lastShortest, framesSeen = 1 / 60, 1 / 60, 0
local workerBudget = Runtime.WorkerBudget

-- workers run on other cores but still inside the same frame, so they have to slow down too when the server struggles
local function updateWorkerBudget(): ()
	local share = workerBudget -- between the two limits nothing changes, with one limit it would flip back and forth
	if averageFrame > 1 / 48 then
		share = Runtime.WorkerBudget * 0.25
	elseif averageFrame < 1 / 54 then
		share = Runtime.WorkerBudget
	end
	if share ~= workerBudget then
		workerBudget = share
		for _, worker in workers do
			worker.actor:SendMessage("budget", share) -- messages are how we reach a script inside another Actor
		end
	end
end

-- decides how much extra time we may take, by comparing this frame with what is normal for this server
local function updateSpare(frameTime: number): ()
	averageFrame += (frameTime - averageFrame) * 0.15 -- running average, single frames jump around by a millisecond or two
	shortestFrame = math.min(shortestFrame, frameTime)
	framesSeen += 1
	if framesSeen >= 150 then -- start over every few seconds, one lucky short frame should not set the standard forever
		lastShortest, shortestFrame, framesSeen = shortestFrame, frameTime, 0
	end

	local normal = math.clamp(math.min(lastShortest, shortestFrame), 1 / 240, 1 / 55) -- clamped so a server that is always slow does not count as normal
	if frameTime > normal * 1.7 then
		spare = 1 -- a real hitch, drop everything extra at once
	elseif averageFrame > normal * 1.08 + 0.0005 then
		spare = math.max(1, spare - 0.12)
	else
		spare = math.min(Runtime.SpareMax, spare + 0.03) -- goes up slower than it comes down, being careful costs nothing
	end
end

-- gives the frame back to the game. With idleTime there is no work left, so it sleeps instead of waking every frame
local function pause(idleTime: number?): ()
	local worked = os.clock() - sliceStart
	stats.busy += worked
	stats.worst = math.max(stats.worst, worked) -- one long frame is what players feel, an average would hide it
	stats.peak = math.max(stats.peak, worked)

	if idleTime then
		task.wait(idleTime)
		spare = 1
	else
		updateSpare(RunService.Heartbeat:Wait()) -- Wait returns how long the frame took, so no extra timing is needed
		updateWorkerBudget()
	end
	sliceStart = os.clock() -- has to come after the wait, or the waiting would count as work
end

-- handed to the builders so they can yield in the middle of a chunk. They pass force between voxel writes, so the
-- writes of one chunk are spread over several frames even when there is time left
local function slice(force: boolean?): ()
	local limit = math.min(budget * spare, math.max(Runtime.FrameBudgetCap, budget)) -- the cap keeps the extra time from growing into a lag spike itself
	if force or os.clock() - sliceStart > limit then
		pause()
	end
end

-- Remembered heights. Terrain and props of a chunk are built at different times but need the same heights, and those
-- are the most expensive part, so they are kept as buffers (44 KB each, a normal table would be many times bigger).
local heightCache: { [number]: CachedHeights } = {}
local cacheCount = 0
local cacheClock = 0 -- goes up on every use, so comparing two entries tells which one was used longer ago

local function rememberHeights(key: number, heights: buffer): ()
	cacheClock += 1
	if not heightCache[key] then
		cacheCount += 1
	end
	heightCache[key] = { heights = heights, lastUsed = cacheClock }
	if cacheCount <= Runtime.ColumnCache then
		return
	end

	-- cache is full: sort by last use, so the chunks nobody asked for in a while go first
	local oldestFirst = {}
	for cachedKey in heightCache do
		table.insert(oldestFirst, cachedKey)
	end
	table.sort(oldestFirst, function(a: number, b: number): boolean
		return heightCache[a].lastUsed < heightCache[b].lastUsed
	end)
	for index = 1, math.ceil(Runtime.ColumnCache / 8) do -- drops an eighth at once, otherwise a full cache sorts on every single insert
		heightCache[oldestFirst[index]] = nil
		cacheCount -= 1
	end
end

-- removes and returns what a worker sent back for a chunk, so the count can never get out of step with the table
local function takeWorkerHeights(key: number): buffer?
	local heights = workerHeights[key]
	if heights then
		workerHeights[key] = nil
		workerHeightsCount -= 1
	end
	return heights
end

-- the points the world gets built around: every player, plus the spot they reach in a few seconds at this speed.
-- Without the second one a fast dragon would always arrive at the edge before its chunks do
local function getFocusPoints(): { Vector3 }
	local points = {}
	for _, player in Players:GetPlayers() do
		local root = player.Character and player.Character:FindFirstChild("HumanoidRootPart")
		if not root then
			continue
		end
		table.insert(points, root.Position)

		local velocity = root.AssemblyLinearVelocity
		if velocity.Magnitude > 10 then -- walking around is slow enough that the normal radius covers it
			local ahead = Vector3.new(velocity.X, 0, velocity.Z) * Runtime.LookAhead -- no Y, diving does not bring you to another chunk
			if ahead.Magnitude > Runtime.LookAheadMax then
				ahead = ahead.Unit * Runtime.LookAheadMax
			end
			table.insert(points, root.Position + ahead)
		end
	end

	local debugFocus = workspace:GetAttribute("WorldDebugFocus") -- set by hand to build somewhere without flying there
	if typeof(debugFocus) == "Vector3" then
		table.insert(points, debugFocus)
	end
	return points
end

-- what a chunk still needs and how urgent that is, or nil if it is finished or too far away
local function getNextStep(point: Vector3, cx: number, cz: number, key: number): (("terrain" | "props")?, number)
	if not terrainDone[key] and not isInside(bakedTerrain, cx, cz) then
		local distance = distanceToChunk(point, cx, cz)
		return if distance <= Runtime.PrefetchRadius then "terrain" else nil, distance
	end
	if not propsLoaded[key] and not isInside(bakedProps, cx, cz) then -- only reached with terrain done, props raycast and sit on it
		local distance = distanceToChunk(point, cx, cz)
		return if distance <= Runtime.PropRadius then "props" else nil, distance + PROP_DELAY
	end
	return nil, 0
end

-- rebuilds the whole queue. Players move all the time, so sorting a fresh list is simpler than fixing the old one
local function buildQueue(points: { Vector3 }): ()
	local jobs: { Job } = {}
	local jobByKey: { [number]: Job } = {}
	local reach = math.ceil(Runtime.PrefetchRadius / CHUNK_SIZE) -- rounded up, a chunk that is only partly in range still counts

	for _, point in points do
		local centerX, centerZ = point.X // CHUNK_SIZE, point.Z // CHUNK_SIZE
		for cz = math.max(centerZ - reach, -HALF_WORLD), math.min(centerZ + reach, HALF_WORLD - 1) do
			for cx = math.max(centerX - reach, -HALF_WORLD), math.min(centerX + reach, HALF_WORLD - 1) do
				if (cx - centerX) ^ 2 + (cz - centerZ) ^ 2 > (reach + 1.5) ^ 2 then
					continue -- the loops cover a square but we want a circle, this drops the corners before any table lookups
				end
				local key = chunkKey(cx, cz)
				local kind, priority = getNextStep(point, cx, cz, key)
				if not kind then
					continue
				end

				local known = jobByKey[key]
				if known then
					known.priority = math.min(known.priority, priority) -- two players near one chunk, the closer one decides
				else
					local job: Job = { priority = priority, cx = cx, cz = cz, key = key, kind = kind }
					jobByKey[key] = job
					table.insert(jobs, job)
				end
			end
		end
	end

	-- closest first, those are the ones a player would see missing
	table.sort(jobs, function(a: Job, b: Job): boolean
		return a.priority < b.priority
	end)
	queue, queueIndex = jobs, 1

	for key in workerHeights do
		if not jobByKey[key] then -- everyone turned around while a worker was busy, keep the result in case they come back
			rememberHeights(key, takeWorkerHeights(key) :: buffer)
		end
	end
end

-- finds loaded props that nobody is near anymore. PropUnloadRadius is bigger than PropRadius, with the same number
-- a player standing on the border would make a chunk load and unload over and over
local function findUnloads(points: { Vector3 }): ()
	table.clear(unloads) -- reuses the same table instead of making a new one every scan
	for key in propsLoaded do
		local cx, cz = chunkFromKey(key)
		local isNeeded = false
		for _, point in points do
			if distanceToChunk(point, cx, cz) < Runtime.PropUnloadRadius then
				isNeeded = true
				break
			end
		end
		if not isNeeded then
			table.insert(unloads, key)
		end
	end
end

-- set the WorldDebug attribute on workspace to true and read WorldGenStats to watch this live
local function publishStats(): ()
	if not workspace:GetAttribute("WorldDebug") then
		return
	end
	local text = "terrain %d props %d unloaded %d busy %.2fs worst %.1fms peak %.1fms queue %d unloads %d budget %.1fms spare x%.2f cached %d workers %d/%d out %d back %d share %.1fms"
	workspace:SetAttribute("WorldGenStats", string.format(text,
		stats.terrain, stats.props, stats.unloaded, stats.busy, stats.worst * 1000, stats.peak * 1000,
		#queue - queueIndex + 1, #unloads, budget * 1000, spare, cacheCount,
		workersReady, #workers, pendingCount, workerHeightsCount, workerBudget * 1000))
	stats.peak = 0 -- starts over, so the next text only shows what happened since this one
end

local lastScan, lastFullScan = -math.huge, -math.huge
local lastPlaces = ""

-- scanning means thousands of lookups per player, so this first checks if there is any reason to do it
local function refreshQueue(): ()
	local now = os.clock()
	local isEmpty = queueIndex > #queue
	if now - lastScan < (if isEmpty then IDLE_SCAN_INTERVAL else SCAN_INTERVAL) then
		return
	end
	lastScan = now

	local points = getFocusPoints()
	local places = table.create(#points)
	for index, point in points do
		places[index] = `{point.X // CHUNK_SIZE}:{point.Z // CHUNK_SIZE}`
	end
	local currentPlaces = table.concat(places, " ") -- one string for where everyone is, comparing it is a single ==

	-- nothing to build and everyone still in the same chunk means the result would be the same as last time
	if not isEmpty or currentPlaces ~= lastPlaces or now - lastFullScan > FULL_SCAN_INTERVAL then
		buildQueue(points)
		findUnloads(points)
		lastPlaces = currentPlaces
		lastFullScan = now
	end
	publishStats()
end

-- answers from the workers. They cannot touch our tables from their own Actor, so everything comes in through this event
local function onWorkerResult(kind: string, id: number, key: number, heights: buffer?, problem: string?): ()
	local worker = workers[id]
	if not worker then
		return
	end
	if kind == "ready" then
		worker.ready = true -- a worker first builds its own copy of the world, until then it cannot answer anything
		workersReady += 1
	elseif kind == "done" then
		worker.pending -= 1
		pendingCount -= 1
		sentToWorker[key] = nil -- also when it failed, so the chunk can be tried again
		if problem then
			warn(`[World] worker {id}: {problem}`)
		elseif heights and not terrainDone[key] and not workerHeights[key] then -- the main thread may have been faster if a player got close
			workerHeights[key] = heights
			workerHeightsCount += 1
		end
	end
end

-- one Actor per worker, because scripts only run in parallel when they are in different Actors
local function startWorkers(): ()
	local override = workspace:GetAttribute("WorldWorkers") -- for comparing worker counts without editing the config
	local count = if typeof(override) == "number" then math.clamp(override // 1, 0, 8) else Runtime.Workers
	if count == 0 then
		return -- still works without workers, the main thread then does all the heights by itself
	end

	local results = Instance.new("BindableEvent")
	results.Name = "WorkerResults"
	results.Event:Connect(onWorkerResult)
	results.Parent = script.Parent

	for id = 1, count do
		local actor = Instance.new("Actor")
		actor.Name = `WorldWorker{id}`
		local copy = script.Parent.Worker:Clone() -- every Actor needs its own copy of the script to run
		copy:SetAttribute("Worker", id) -- the copy reads this and sends it back, so we know who is answering
		copy.Parent = actor
		workers[id] = { actor = actor, ready = false, pending = 0 }
		actor.Parent = script.Parent -- last, the script starts running here and has to find its id
	end
end

-- first terrain job from startIndex on that a worker can take, and where to continue searching after it
local function findWorkerJob(startIndex: number): (Job?, number)
	for index = startIndex, #queue do
		local job = queue[index]
		local key = job.key
		-- chunks right next to a player are left out: workers only get a small slice per frame, the main thread is faster
		if job.kind == "terrain" and job.priority >= Runtime.UrgentNear
			and not (terrainDone[key] or sentToWorker[key] or workerHeights[key]) then
			return job, index + 1
		end
	end
	return nil, #queue + 1
end

-- keeps the workers supplied. Two jobs each, so one is already waiting when they finish the other
local function sendToWorkers(): ()
	local searchFrom = queueIndex
	for round = 1, 2 do -- everyone gets a first job before anyone gets a second
		for _, worker in workers do
			if not worker.ready or worker.pending >= round or pendingCount + workerHeightsCount >= MAX_PENDING then
				continue
			end
			local job
			job, searchFrom = findWorkerJob(searchFrom)
			if not job then
				return
			end
			sentToWorker[job.key] = true -- marked before sending, so the next worker in this loop skips it
			worker.pending += 1
			pendingCount += 1
			worker.actor:SendMessage("heights", job.cx, job.cz, job.key)
		end
	end
end

-- everything a builder needs to know about a chunk, reusing heights whenever a worker or the cache already has them
local function loadColumns(cx: number, cz: number, key: number): any
	local cached = heightCache[key]
	local heights = takeWorkerHeights(key) or (cached and cached.heights)
	local columns
	if heights then
		columns = TerrainBuilder.unpack(world, cx, cz, heights)
	else
		columns = TerrainBuilder.heights(world, cx, cz, slice)
		heights = TerrainBuilder.pack(columns)
	end
	rememberHeights(key, heights) -- also for cached ones, using it again makes it the newest
	TerrainBuilder.climate(world, columns, slice)
	return columns
end

-- turns the heights into real voxels, only the main thread is allowed to do that part
local function buildTerrain(cx: number, cz: number, key: number): ()
	TerrainBuilder.write(world, loadColumns(cx, cz, key), slice)
	terrainDone[key] = true -- after the write, it yields and props must not start on half a chunk
	stats.terrain += 1
end

-- trees, rocks and buildings of one chunk, all in one folder so they can be removed together later
local function buildProps(cx: number, cz: number, key: number): ()
	local columns = loadColumns(cx, cz, key)
	local leftover = propsFolder:FindFirstChild(`C_{cx}_{cz}`)
	if leftover then
		leftover:Destroy() -- would otherwise put every tree there twice
	end
	propsLoaded[key] = WorldBuilder.buildProps(world, columns, slice, propsFolder)
	stats.props += 1
end

-- takes away the props of one chunk that was left behind. Returns if there was anything to do
local function unloadOne(): boolean
	local key = table.remove(unloads)
	local folder = key and propsLoaded[key]
	if not folder then
		return false
	end
	budget = Runtime.FrameBudget -- never urgent, nobody is there to see it
	for _, child in folder:GetChildren() do
		child:Destroy()
		slice() -- one by one, destroying the whole folder in one go is a visible hitch
	end
	folder:Destroy()
	propsLoaded[key] = nil -- forgetting it is what lets the chunk load again when someone comes back
	stats.unloaded += 1
	return true
end

-- the closest job that can be done right now, which is not always the first one in the queue
local function findJob(): Job?
	while queue[queueIndex] and (if queue[queueIndex].kind == "terrain" then terrainDone else propsLoaded)[queue[queueIndex].key] do
		queueIndex += 1 -- finished ones at the front are skipped for good, so the search below stays short
	end
	for index = queueIndex, #queue do
		local job = queue[index]
		if job.kind == "props" then
			if not propsLoaded[job.key] then
				return job
			end
		elseif not terrainDone[job.key] then
			-- with workers running we wait for their heights and do something else meanwhile,
			-- only a chunk close to a player that no worker has yet is worth working out here
			local isUrgent = job.priority < Runtime.UrgentNear and not sentToWorker[job.key]
			if workersReady == 0 or workerHeights[job.key] or isUrgent then
				return job
			end
		end
	end
	return nil
end

-- builds one chunk. A broken chunk gets marked as done anyway, retrying it would fail the same way every frame
local function runJob(job: Job): ()
	-- the closer the chunk, the more of the frame we may use. Smoothstep so the budget never jumps
	local urgency = Noise.smoothstep(Runtime.UrgentFar, Runtime.UrgentNear, job.priority)
	budget = Runtime.FrameBudget + (Runtime.FrameBudgetMax - Runtime.FrameBudget) * urgency

	local build = if job.kind == "terrain" then buildTerrain else buildProps
	local success, problem = pcall(build, job.cx, job.cz, job.key) -- one bad chunk must not stop the loop for the whole server
	if success then
		return
	end
	warn(`[World] chunk {job.cx},{job.cz} ({job.kind}) failed: {problem}`)
	if job.kind == "terrain" then
		terrainDone[job.key] = true
	else
		propsLoaded[job.key] = propsFolder:FindFirstChild(`C_{job.cx}_{job.cz}`) or Instance.new("Folder") -- keeps the half built one, so it gets unloaded later
	end
end

-- reads which chunks were saved into the place. Only counts if the seed matches, otherwise the borders would not line up
local function readBakedArea(): ()
	local bakedSeed = workspace:GetAttribute("WorldBakedSeed")
	if bakedSeed == nil then
		return
	elseif bakedSeed ~= world.seed then
		warn(`[World] the baked area was made with seed {bakedSeed} but the world seed is {world.seed}: the whole world is generated at runtime`)
		return
	end

	-- terrain and props are baked separately, so both areas are read the same way here
	local function readBox(name: string): ChunkBox?
		local min, max = workspace:GetAttribute(name), workspace:GetAttribute(name .. "Max")
		if typeof(min) == "Vector3" and typeof(max) == "Vector3" then
			return { minX = min.X, minZ = min.Y, maxX = max.X, maxZ = max.Y } -- the baker stores chunk z in Y, not in Z
		end
		return nil
	end
	bakedTerrain = readBox("WorldBakedChunks") or bakedTerrain
	bakedProps = readBox("WorldBakedPropChunks") or bakedProps
end

-- called once by WorldServer. Sets everything up and leaves the build loop running in its own thread
function ChunkManager.start(): ()
	local startTime = os.clock()
	world = WorldGenerator.get()
	propsFolder = WorldBuilder.folder():FindFirstChild("Props")
	readBakedArea()
	print(string.format("[World] seed %d ready in %.1fs (%d lakes, %d river chains, %d waterfalls)",
		world.seed, os.clock() - startTime, #world.lakes, #world.rivers.chains, #world.falls))
	startWorkers()

	-- own thread, otherwise WorldServer would be stuck in this endless loop
	task.spawn(function(): ()
		sliceStart = os.clock()
		while true do
			refreshQueue()
			sendToWorkers()
			local didWork = unloadOne()
			local job = findJob()
			if job then
				runJob(job)
				didWork = true
			end

			if didWork then
				slice() -- only yields if there is no time left, so several small chunks can fit in one frame
			elseif pendingCount + workerHeightsCount > 0 then
				pause() -- a worker is about to answer, look again next frame
			else
				pause(0.25)
			end
		end
	end)
end

return ChunkManager
```
