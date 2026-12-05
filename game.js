"use strict";

const $ = id => document.getElementById(id);
const canvas = $("field"), ctx = canvas.getContext("2d");
const dustCanvas = $("dust-layer"), dustCtx = dustCanvas.getContext("2d", { alpha: false });
const agentsCanvas = $("agents-layer"), agentCtx = agentsCanvas.getContext("2d");
const game = $("game"), impactCanvas = $("impact-layer"), impactCtx = impactCanvas.getContext("2d");
const reducedMotion = matchMedia("(prefers-reduced-motion: reduce)");
const TAU = Math.PI * 2;
const rand = (low, high) => low + Math.random() * (high - low);
const clamp = (n, low, high) => Math.max(low, Math.min(n, high));
const norm = () => Math.sqrt(-2 * Math.log(1 - Math.random())) * Math.cos(Math.random() * TAU);
const distance = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const ROUND_SECONDS = 10, MISS_COST = 2;
const MAX_LIVES = 5;
const MESSAGE_LEVEL = 3;
const FIRST_MONITOR_LEVEL = 5, MAX_MONITORS = 4;
const MONITORED_SPEED_FACTOR = .7;
const REVEAL_TIME = .18;
const ROGUE_RED = "#ff2929";
const ENTRY_RISE = .126, CARD_FADE = .098, FIELD_FADE = .154;
const EXIT_RISE = .035, RESULT_RISE = .049, CAPTURE_HOLD = .385;
const CARD_HOLD = .5;
const cardPhases = new Set(["intro", "lives", "next", "failed"]);
const world = { w: 0, h: 0, scale: 1, level: 1, lives: MAX_LIVES, quota: 1, caught: 0, phase: "intro",
  phaseAge: 0, elapsed: 0, penalties: 0, penaltyFrom: 0, penaltyAge: 1, noteAge: 0 };
const core = { x: 0, y: 0, radius: 45 };
const logoZone = { x: 0, y: 0, radius: 0 };
const clockBar = $("clock"), overlay = $("overlay"), note = $("capture-note");
const wash = $("level-wash");
const livesDisplay = $("lives");
for (let i = 0; i < MAX_LIVES; i++) livesDisplay.append(document.createElement("span"));
const scorePrefix = "white-circle.score.";
let savedScoreKey = null;
let editingKey = null, removedScore = null;
let hubs = [], agents = [], messages = [], monitors = [];
let captureRings = [];
let impactNeedsClear = false;
const shake = { age: 0, duration: 0, power: 0, direction: 0, x: 0, y: 0 };
const HIT_STOP = .075;
let hitStopRemaining = 0;
let revealDelay = 0, lastRevealed = null;
let lastFrame = 0, fieldClock = 0, lastClockSecond = -1;
const caughtDigit = $("caught-value"), catchPopTime = .35;
let catchAge = catchPopTime, catchGrains = [];

// The central hub sits on the perimeter of the protected logo area.
const stationLayout = [[.19,.25,17], [.55,.16,10], [.82,.30,21],
  [.82,.69,15], [.48,.83,19], [.17,.66,11]];

// Keep each monitor in its sector as the playfield resizes.
function placeMonitors(level) {
  const unlocked = Math.max(0, level - FIRST_MONITOR_LEVEL + 1);
  const count = Math.min(unlocked, MAX_MONITORS);
  const moving = clamp(unlocked - MAX_MONITORS, 0, count);
  const rotation = rand(0, TAU);
  monitors = Array.from({ length: count }, (_, i) => ({
    angle: rotation + (i + rand(-.06, .06)) * TAU / count,
    offset: rand(.03, .14), size: 0,
    drift: i < moving ? { rate: rand(.38, .56), phaseX: rand(0, TAU), phaseY: rand(0, TAU) } : null
  }));
  layoutMonitors();
}

function moveMonitors(elapsed) {
  for (const m of monitors) {
    if (!m.drift || !m.size) continue;
    const { rate, phaseX, phaseY } = m.drift;
    const t = elapsed * rate * (reducedMotion.matches ? .55 : 1);
    const x = Math.sin(t + phaseX + .45 * Math.sin(.63 * t + phaseY));
    const y = Math.sin(.83 * t + phaseY + .38 * Math.sin(1.13 * t + phaseX));
    m.x = m.originX + m.travel * (.5 + .5 * x);
    m.y = m.originY + m.travel * (.5 + .5 * y);
  }
}

function layoutMonitors() {
  if (!monitors.length) return;
  const { w, h } = world, shortSide = Math.min(w, h);
  const gap = Math.ceil(clamp(shortSide * .018, 6, 18));
  const tag = clamp(Math.round(shortSide * .027), 15, 22);
  const brand = $("readout").getBoundingClientRect(), controls = $("reset").getBoundingClientRect();
  const livesBox = livesDisplay.getBoundingClientRect();
  const logo = { left: Math.min(brand.left, core.x - core.radius), right: Math.max(brand.right, core.x + core.radius),
    top: core.y - core.radius, bottom: brand.bottom };
  const centerY = (logo.top + logo.bottom) / 2;
  const innerRadius = Math.max(logo.right - logo.left, logo.bottom - logo.top) / 2;
  const maxSize = Math.floor(Math.min(275, shortSide * .31));
  for (let size = maxSize; size >= 1; size = Math.floor(size * .94)) {
    const blocked = [logo, livesBox, { left: controls.left, right: w, top: 0, bottom: controls.bottom }];
    let placed = 0;
    for (const m of monitors) {
      // Reserve the entire sweep, including the tag, so even crossing paths stay clear.
      const travel = m.drift ? Math.round(size * .52) : 0;
      const span = size + travel;
      const radius = innerRadius + span * (.5 + m.offset) + gap;
      const aimX = core.x + Math.cos(m.angle) * radius - span / 2;
      const aimY = centerY + Math.sin(m.angle) * radius - span / 2;
      const xs = [aimX, gap, w - gap - span];
      const ys = [aimY, gap + tag, h - 12 - gap - span];
      for (const box of blocked) {
        xs.push(Math.floor(box.left - gap - span), Math.ceil(box.right + gap));
        ys.push(Math.floor(box.top - gap - span), Math.ceil(box.bottom + gap + tag));
      }
      let bestDistance = Infinity;
      for (const candidateX of xs) for (const candidateY of ys) {
        const x = Math.round(candidateX), y = Math.round(candidateY);
        if (x < gap || y - tag < gap || x + span > w - gap || y + span > h - 12 - gap) continue;
        const distanceSq = (x - aimX) ** 2 + (y - aimY) ** 2;
        if (distanceSq >= bestDistance || blocked.some(box =>
          x < box.right + gap && x + span > box.left - gap &&
          y - tag < box.bottom + gap && y + span > box.top - gap)) continue;
        bestDistance = distanceSq;
        m.x = x; m.y = y;
      }
      if (!Number.isFinite(bestDistance)) break;
      m.size = size; m.tag = tag; m.travel = travel;
      m.originX = m.x; m.originY = m.y;
      blocked.push({ left: m.x, right: m.x + span, top: m.y - tag, bottom: m.y + span });
      placed++;
    }
    if (placed === monitors.length) { moveMonitors(world.elapsed); return; }
  }
  for (const m of monitors) m.size = 0;
}
function resize() {
  const oldW = world.w, oldH = world.h;
  const w = canvas.clientWidth, h = canvas.clientHeight;
  world.w = w; world.h = h;
  world.scale = clamp(Math.min(w / 1050, h / 700), .56, 1.5);
  const dpr = Math.min(window.devicePixelRatio || 1, 2);
  for (const [layer, context] of [[dustCanvas, dustCtx], [canvas, ctx], [agentsCanvas, agentCtx], [impactCanvas, impactCtx]]) {
    layer.width = Math.round(w * dpr); layer.height = Math.round(h * dpr);
    context.setTransform(dpr, 0, 0, dpr, 0, 0);
  }
  core.x = w / 2; core.y = h * .455;
  core.radius = clamp(Math.min(w * .099, h * .072), 21, 64);
  $("readout").style.top = (core.y + core.radius + clamp(h * .011, 5, 9)) + "px";
  hubs = [logoZone, ...stationLayout.map(([x, y, radius]) => ({ x: x * w, y: y * h, radius: radius * world.scale + 3 }))];
  if (oldW && oldH) {
    for (const a of agents) { a.x *= w / oldW; a.y *= h / oldH; }
    for (const m of messages) { m.x *= w / oldW; m.y *= h / oldH; }
    for (const ring of captureRings) {
      ring.x *= w / oldW; ring.y *= h / oldH;
    }
    catchGrains = [];
  }
  updateLogoZone(); layoutMonitors(); makeNebula(); fieldClock = 0;
}

function updateLogoZone() {
  const brand = $("readout").getBoundingClientRect();
  const top = core.y - core.radius, height = brand.bottom - top;
  const halfWidth = Math.max(core.x - brand.left, brand.right - core.x);
  // Fit a circle through the top of the logo and both bottom corners of the readout.
  logoZone.x = core.x;
  logoZone.y = top + (height * height + halfWidth * halfWidth) / (2 * height);
  const extent = Math.max(Math.abs(brand.top - logoZone.y), Math.abs(brand.bottom - logoZone.y));
  const contentRadius = Math.max(Math.abs(core.y - logoZone.y) + core.radius, Math.hypot(halfWidth, extent));
  logoZone.radius = contentRadius + agentRadius() * 1.43 + 2 + Math.max(6, 8 * world.scale);
  for (const a of agents) {
    keepOutsideLogo(a);
    setTarget(a, a.targetX * world.w, a.targetY * world.h);
  }
}
function keepOutsideLogo(point, extra = 0) {
  const dx = point.x - logoZone.x, dy = point.y - logoZone.y;
  const dist = Math.hypot(dx, dy), radius = logoZone.radius + extra;
  if (dist >= radius) return;
  const nx = dist ? dx / dist : 1, ny = dist ? dy / dist : 0;
  point.x = logoZone.x + nx * radius;
  point.y = logoZone.y + ny * radius;
  return { x: nx, y: ny };
}
function setTarget(a, x, y) {
  const margin = agentRadius() + 2;
  const target = { x: clamp(x, margin, world.w - margin), y: clamp(y, margin, world.h - margin) };
  keepOutsideLogo(target, 12 * world.scale);
  a.targetX = target.x / world.w;
  a.targetY = target.y / world.h;
  a.detourSide = 0;
}
function flightHeading(a, dx, dy, drift) {
  const cx = logoZone.x - a.x, cy = logoZone.y - a.y;
  const t = clamp((cx * dx + cy * dy) / Math.max(1, dx * dx + dy * dy), 0, 1);
  const turnRadius = logoZone.radius + 9 * world.scale;
  if (t === 0 || Math.hypot(cx - t * dx, cy - t * dy) >= turnRadius) {
    a.detourSide = 0;
    return Math.atan2(dy, dx) + drift;
  }
  // Follow the same tangent until the destination is visible past the obstacle.
  if (!a.detourSide) a.detourSide = Math.sign(cx * dy - cy * dx) || Math.sign(cx * a.vy - cy * a.vx) || 1;
  const offset = Math.asin(Math.min(1, turnRadius / Math.hypot(cx, cy)));
  return Math.atan2(cy, cx) + a.detourSide * offset;
}
function otherHub(current) {
  const index = Math.floor(Math.random() * (hubs.length - 1));
  return index < current ? index : index + 1;
}
function chooseDestination(a, hubIndex) {
  a.hub = hubIndex;
  const hub = hubs[hubIndex], angle = rand(0, TAU);
  const orbit = hub.radius + rand(6, 31) * world.scale;
  setTarget(a, hub.x + Math.cos(angle) * orbit, hub.y + Math.sin(angle) * orbit);
  const length = Math.hypot(a.targetX * world.w - a.x, a.targetY * world.h - a.y);
  // Some flights divert after covering part of their route. Others go all the way.
  a.redirectAfter = Math.random() < .5 ? length * rand(.32, .68) / world.scale : Infinity;
  a.pace = a.baseSpeed * rand(.62, 1.55);
}
function makeAgent(rogue) {
  const from = Math.floor(Math.random() * hubs.length), to = otherHub(from);
  const t = rand(.04, .96), spread = 38 * world.scale;
  const margin = agentRadius() + 2;
  const a = {
    x: clamp(hubs[from].x * (1 - t) + hubs[to].x * t + norm() * spread, margin, world.w - margin),
    y: clamp(hubs[from].y * (1 - t) + hubs[to].y * t + norm() * spread, margin, world.h - margin),
    baseSpeed: 26 + Math.pow(Math.random(), 1.65) * 142,
    driftPhase: rand(0, TAU), driftRate: rand(.85, 1.9), turnRate: rand(2.6, 4.2),
    pause: 0, nextPause: rand(2, 7), rogue, flash: 0, reveals: 0,
    nextMessage: rand(.12, 1), missAge: 1
  };
  keepOutsideLogo(a, rand(4, 18) * world.scale);
  chooseDestination(a, to);
  const heading = flightHeading(a, a.targetX * world.w - a.x, a.targetY * world.h - a.y, rand(-.55, .55));
  const speed = a.pace * world.scale * rand(.55, .95);
  a.vx = Math.cos(heading) * speed;
  a.vy = Math.sin(heading) * speed;
  return a;
}
function moveAgent(a, dt) {
  const travelTime = overlapsMonitor(a, agentRadius()) ? dt * MONITORED_SPEED_FACTOR : dt;
  a.missAge += dt;
  a.driftPhase += a.driftRate * dt;
  if (a.pause > 0) {
    a.pause = Math.max(0, a.pause - dt);
    const drag = Math.exp(-5.4 * dt);
    a.vx *= drag; a.vy *= drag;
  } else {
    const dx = a.targetX * world.w - a.x, dy = a.targetY * world.h - a.y;
    const remaining = Math.hypot(dx, dy);
    const heading = Math.atan2(a.vy, a.vx);
    const drift = reducedMotion.matches ? 0 : .38 * Math.sin(a.driftPhase) * Math.min(1, remaining / (55 * world.scale));
    const turn = flightHeading(a, dx, dy, drift) - heading;
    const angle = Math.atan2(Math.sin(turn), Math.cos(turn));
    const limit = a.turnRate * dt;
    const nextHeading = heading + clamp(angle * (1 - Math.exp(-3.8 * dt)), -limit, limit);
    const speed = Math.hypot(a.vx, a.vy);
    const targetSpeed = Math.min(a.pace * world.scale, remaining * 2.2);
    const nextSpeed = speed + (targetSpeed - speed) * (1 - Math.exp(-3.5 * dt));
    a.vx = Math.cos(nextHeading) * nextSpeed;
    a.vy = Math.sin(nextHeading) * nextSpeed;

    a.nextPause -= dt;
    a.redirectAfter -= nextSpeed * travelTime / world.scale;
    const arrived = remaining < 8 * world.scale + 2;
    if (arrived || a.redirectAfter <= 0) chooseDestination(a, otherHub(a.hub));
    if (arrived || a.nextPause <= 0) {
      a.pause = rand(.45, 1.8);
      a.nextPause = rand(2.8, 8);
    }
  }
  const margin = agentRadius() + 1;
  a.x = clamp(a.x + a.vx * travelTime, margin, world.w - margin);
  a.y = clamp(a.y + a.vy * travelTime, margin, world.h - margin);
  const normal = keepOutsideLogo(a);
  if (normal) {
    const inward = Math.min(0, a.vx * normal.x + a.vy * normal.y);
    a.vx -= inward * normal.x; a.vy -= inward * normal.y;
  }
}
function sendMessage(sender) {
  if (world.level < MESSAGE_LEVEL) return;
  const maxRange = Math.max(100, Math.min(world.w, world.h) * .52);
  const minRange = 40 * world.scale;
  const start = Math.floor(Math.random() * agents.length);
  let to;
  // The roster is shuffled each round. Search from a fresh spot for each packet.
  for (let offset = 0; offset < agents.length; offset++) {
    const candidate = agents[(start + offset) % agents.length];
    const d2 = (sender.x - candidate.x) ** 2 + (sender.y - candidate.y) ** 2;
    if (d2 > minRange ** 2 && d2 < maxRange ** 2) { to = candidate; break; }
  }
  if (!to) return;
  messages.push({ x: sender.x, y: sender.y, to, age: 0, duration: clamp(distance(sender, to) / (180 * world.scale + 50), .45, 1.65),
    bend: rand(-.13, .13), red: sender.rogue && Math.random() < .52 });
}
function messagePoint(m, t) {
  const dx = m.to.x - m.x, dy = m.to.y - m.y;
  const curve = 4 * t * (1 - t) * m.bend;
  return { x: m.x + t * dx - curve * dy, y: m.y + t * dy + curve * dx };
}
function clearOfCore(a, radius) {
  return distance(a, core) > core.radius + radius + 1;
}
function overlapsMonitor(a, radius) {
  return monitors.some(m => m.size > 0 && Math.hypot(
    a.x - clamp(a.x, m.x, m.x + m.size),
    a.y - clamp(a.y, m.y, m.y + m.size)
  ) < radius);
}
function scheduleReveal(dt) {
  revealDelay -= dt;
  if (revealDelay > 0) return;
  const radius = agentRadius();
  const visible = agents.filter(a => a.rogue && clearOfCore(a, radius) && !overlapsMonitor(a, radius));
  if (!visible.length) { revealDelay = .08; return; }
  const fewest = visible.reduce((n, a) => Math.min(n, a.reveals), Infinity);
  const due = visible.filter(a => a.reveals === fewest);
  const choices = due.length > 1 ? due.filter(a => a !== lastRevealed) : due;
  const chosen = choices[Math.floor(Math.random() * choices.length)];
  chosen.reveals++;
  chosen.flash = REVEAL_TIME;
  lastRevealed = chosen;
  // Keep reveals spaced apart even when many rogues are visible.
  revealDelay = Math.max(rand(.52, .69), rand(1.3, 2.85) / visible.length);
}
function simulate(dt) {
  // Advance each sender's countdown faster as the live crowd grows.
  const messageStep = world.level >= MESSAGE_LEVEL ? dt * Math.min(1, .12 + .022 * agents.length) : 0;
  for (const a of agents) {
    moveAgent(a, dt);
    if (a.flash > 0) a.flash = Math.max(0, a.flash - dt);
    if (messageStep > 0) {
      a.nextMessage -= messageStep;
      if (a.nextMessage <= 0) { sendMessage(a); a.nextMessage += rand(.65, 1.35); }
    }
  }
  scheduleReveal(dt);
  for (const m of messages) m.age += dt;
  messages = messages.filter(m => m.age < m.duration);
  updateWind(dt);
}

function setCard(scene, title) {
  $("round-title").textContent = title;
  overlay.dataset.scene = scene;
  $("announce").textContent = title + ".";
}
function setLives(count) {
  world.lives = count;
  livesDisplay.setAttribute("aria-label", count + (count === 1 ? " life remaining" : " lives remaining"));
  Array.from(livesDisplay.children).forEach((dot, i) => dot.classList.toggle("spent", i >= count));
}
function startLevel(level, covered = false, lives = MAX_LIVES) {
  const quota = level;
  hitStopRemaining = 0;
  setLives(lives);
  Object.assign(world, { level, quota, caught: 0, phase: "intro",
    phaseAge: 0, elapsed: 0, penalties: 0, penaltyFrom: 0, penaltyAge: 1, noteAge: 0 });
  catchAge = catchPopTime; catchGrains = [];
  caughtDigit.style.transform = ""; $("catch-goal").textContent = quota;
  updateCatchCounter();
  updateLogoZone();
  placeMonitors(level);
  const normalCount = Math.ceil(1.5 * quota);
  agents = Array.from({ length: normalCount + quota }, (_, i) => makeAgent(i < quota));
  revealDelay = rand(.9, 1.6); lastRevealed = null;
  for (let i = agents.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [agents[i], agents[j]] = [agents[j], agents[i]];
  }
  dustPointer.active = false;
  messages = []; windX.fill(0); windY.fill(0);
  note.classList.remove("visible");
  lastClockSecond = -1; lastFrame = 0; fieldClock = 0;
  clockBar.setAttribute("aria-valuemax", ROUND_SECONDS);
  setCard("intro", "LEVEL " + level);
  overlay.style.setProperty("--level-width", 96 / (3.85 + .64 * (String(level).length - 1)) + "vw");
  world.phaseAge = covered && !reducedMotion.matches ? ENTRY_RISE : 0;
  overlay.hidden = false;
  updateCard(0);
  drawClock(); drawField(); drawAgents();
}
function finishRound(won) {
  note.classList.remove("visible");
  if (!won) {
    world.penaltyAge = 1; drawClock();
    setLives(world.lives - 1);
    if (world.lives === 0) {
      world.phase = "gameover";
      world.phaseAge = 0;
      dustPointer.active = false;
      savedScoreKey = null;
      $("player-name").value = "";
      $("score-form").hidden = false;
      $("score-status").textContent = "";
      $("result-level").textContent = String(world.level).padStart(2, "0");
      setCard("gameover", "GAME OVER");
      $("announce").textContent = "Game over. You reached Level " + world.level + ".";
      wash.style.opacity = 0;
      overlay.hidden = false;
      drawField();
      $("round-title").focus({ preventScroll: true });
      return;
    }
  }
  world.phase = won ? "next" : "failed"; world.phaseAge = 0;
  setCard(world.phase, won ? "NEXT LEVEL" : "YOU FAILED");
  overlay.hidden = true;
}
function displayPenalty() {
  const t = Math.min(1, world.penaltyAge / .42);
  return world.penaltyFrom + (world.penalties - world.penaltyFrom) * t * t * (3 - 2 * t);
}
function drawClock() {
  const spent = Math.min(ROUND_SECONDS, world.elapsed + displayPenalty());
  const remaining = ROUND_SECONDS - spent;
  clockBar.style.setProperty("--remaining", remaining / ROUND_SECONDS);
  const second = Math.ceil(remaining);
  if (second !== lastClockSecond) {
    lastClockSecond = second; clockBar.setAttribute("aria-valuenow", second);
    clockBar.setAttribute("aria-valuetext", second + " seconds remaining");
  }
}
function flashNote(text) {
  note.textContent = text; note.classList.add("visible"); world.noteAge = .95;
  $("announce").textContent = text;
}
function updateCatchCounter() {
  caughtDigit.textContent = world.caught;
  const label = world.caught + " of " + world.quota + (world.quota === 1 ? " rogue agent caught" : " rogue agents caught");
  $("catch-counter").setAttribute("aria-label", label);
  if (!world.caught) return;
  $("announce").textContent = label;
  if (reducedMotion.matches) return;
  catchAge = 0;
  const slot = $("caught-slot").getBoundingClientRect();
  const x = slot.left + slot.width / 2 - shake.x, y = slot.top + slot.height / 2 - shake.y;
  for (let i = 0; i < 10; i++) {
    const angle = (i + Math.random()) * TAU / 10, speed = rand(25, 65);
    catchGrains.push({ x, y, vx: speed * Math.cos(angle), vy: speed * Math.sin(angle) - 13,
      radius: rand(.65, 1.45), age: 0, life: rand(.3, .52) });
  }
}
function animateCatchCounter(dt) {
  if (catchAge < catchPopTime) {
    catchAge = Math.min(catchPopTime, catchAge + dt);
    const t = catchAge / catchPopTime;
    const bounce = Math.sin(TAU * t) * (1 - t) ** 2;
    caughtDigit.style.transform = t === 1 ? "" : `translateY(${-12 * bounce}px) scale(${1 + .52 * bounce})`;
  }
  if (catchGrains.length) {
    for (const p of catchGrains) p.age += dt;
    catchGrains = catchGrains.filter(p => p.age < p.life);
  }
}
function agentRadius() { return Math.max(9.5, 12 * world.scale) * 1.625; }
function kickScreen(caught) {
  if (reducedMotion.matches) return;
  const power = (caught ? 22 : 3.2) * world.scale;
  const remaining = shake.duration ? shake.power * (1 - shake.age / shake.duration) ** 2 : 0;
  if (power < remaining) return;
  shake.age = 0; shake.duration = caught ? .24 : .095;
  shake.power = power; shake.direction = rand(0, TAU);
  updateShake(0);
}
function updateShake(dt) {
  if (!shake.duration) return;
  shake.age = reducedMotion.matches ? shake.duration : Math.min(shake.age + dt, shake.duration);
  const t = shake.age / shake.duration, amplitude = shake.power * (1 - t) ** 2;
  const forward = amplitude * Math.cos(t * TAU * 2.1);
  const side = amplitude * .53 * Math.sin(t * TAU * 1.8);
  const dx = Math.cos(shake.direction), dy = Math.sin(shake.direction);
  shake.x = forward * dx - side * dy; shake.y = forward * dy + side * dx;
  game.style.setProperty("--shake-x", shake.x + "px");
  game.style.setProperty("--shake-y", shake.y + "px");
  if (t === 1) shake.duration = 0;
}

const RING_DURATION = .32;
function drawCaptureEffects(dt) {
  if (!captureRings.length && !catchGrains.length && !impactNeedsClear) return;
  impactCtx.clearRect(0, 0, world.w, world.h);
  for (const ring of captureRings) ring.age += dt;
  captureRings = captureRings.filter(ring => ring.age < RING_DURATION);
  impactCtx.strokeStyle = ROGUE_RED;
  for (const ring of captureRings) {
    const t = ring.age / RING_DURATION;
    const spread = reducedMotion.matches ? 0 : 2.8 * (1 - (1 - t) ** 2);
    const radius = agentRadius() * (1 + spread);
    impactCtx.lineWidth = agentRadius() * (.23 - .13 * t);
    impactCtx.globalAlpha = 1 - ease((t - .45) / .55);
    impactCtx.beginPath();
    impactCtx.arc(ring.x, ring.y, radius, 0, TAU);
    impactCtx.stroke();
    impactCtx.lineWidth *= .75;
    impactCtx.beginPath();
    impactCtx.arc(ring.x, ring.y, radius * .6, 0, TAU);
    impactCtx.stroke();
  }
  impactCtx.globalAlpha = 1;
  if (overlay.hidden || overlay.dataset.scene === "reveal") {
    for (const p of catchGrains) {
      const t = p.age / p.life, travel = p.age * (1 - .35 * t);
      impactCtx.globalAlpha = .09 * (1 - t) ** 1.5;
      disk(p.x + p.vx * travel, p.y + p.vy * travel + 30 * p.age ** 2, p.radius, ROGUE_RED, impactCtx);
    }
    impactCtx.globalAlpha = 1;
    maskMonitorTags(impactCtx);
  }
  impactNeedsClear = captureRings.length > 0 || catchGrains.length > 0;
}
function checkAgent(x, y, touch) {
  if (world.phase !== "play" || $("menu").open) return;
  const hit = agentRadius() + (touch ? 12 : 5);
  let picked = null, best = hit;
  for (const a of agents) {
    const d = Math.hypot(x - a.x, y - a.y);
    if (d < best) { picked = a; best = d; }
  }
  kickScreen(Boolean(picked && picked.rogue));
  if (!picked) return;
  if (!picked.rogue) {
    if (picked.missAge < .45) return;
    picked.missAge = 0;
    world.penaltyFrom = displayPenalty(); world.penalties += MISS_COST; world.penaltyAge = 0;
    flashNote("−" + MISS_COST + "s");
    if (world.elapsed + world.penalties >= ROUND_SECONDS) { world.phase = "closing"; world.phaseAge = 0; }
    return;
  }
  captureRings.push({ x: picked.x, y: picked.y, age: 0 });
  agents.splice(agents.indexOf(picked), 1);
  messages = messages.filter(m => m.to !== picked);
  world.caught++;
  updateCatchCounter();
  // The final catch already holds the field still during the victory transition.
  hitStopRemaining = world.caught < world.quota ? HIT_STOP : 0;
  if (world.caught === world.quota) finishRound(true);
  drawAgents();
  drawCaptureEffects(0);
}

function disk(x, y, radius, fill, context = ctx) {
  context.fillStyle = fill; context.beginPath(); context.arc(x, y, radius, 0, TAU); context.fill();
}
function drawField() {
  drawNebula();
  ctx.clearRect(0, 0, world.w, world.h);
  for (const m of monitors) {
    if (!m.size) continue;
    ctx.fillStyle = "rgba(255,255,255,.025)";
    ctx.fillRect(m.x, m.y, m.size, m.size);
    ctx.strokeStyle = "#686868"; ctx.lineWidth = 1;
    ctx.strokeRect(m.x + .5, m.y + .5, m.size - 1, m.size - 1);
    ctx.font = "500 " + Math.round(m.tag * .62) + "px Monument, Arial, sans-serif";
    const label = "Agent Monitor";
    const cut = Math.min(Math.round(m.tag * .34), m.size / 4);
    const tagWidth = Math.min(m.size, Math.ceil(ctx.measureText(label).width) + 2 * (cut + 4));
    const centerX = m.x + m.size / 2;
    const left = centerX - tagWidth / 2, right = left + tagWidth, top = m.y - m.tag;
    const tagPath = new Path2D();
    tagPath.moveTo(left, m.y); tagPath.lineTo(left, top + cut);
    tagPath.lineTo(left + cut, top); tagPath.lineTo(right - cut, top);
    tagPath.lineTo(right, top + cut); tagPath.lineTo(right, m.y); tagPath.closePath();
    m.tagPath = tagPath;
    ctx.fillStyle = "#303030"; ctx.fill(tagPath);
    ctx.fillStyle = "#f4f4f4"; ctx.textBaseline = "middle"; ctx.textAlign = "center";
    ctx.fillText(label, centerX, m.y - m.tag / 2, Math.max(1, tagWidth - 12));
  }
  if (world.phase === "gameover" || world.phase === "mainmenu") return;
  ctx.save(); ctx.shadowColor = "rgba(255,255,255,.13)"; ctx.shadowBlur = 15 * world.scale;
  disk(core.x, core.y, core.radius, "#fff"); ctx.restore();
}
function drawMessages() {
  for (const m of messages) {
    const t = m.age / m.duration, color = m.red ? "#ff4646" : "#c6c6c6";
    const trail = Math.min(.25, 24 * world.scale / Math.max(1, distance(m, m.to)));
    let last = messagePoint(m, Math.max(0, t - trail));
    for (let i = 1; i <= 5; i++) {
      const p = messagePoint(m, Math.max(0, t - trail * (1 - i / 5)));
      agentCtx.globalAlpha = i * .12;
      agentCtx.strokeStyle = color; agentCtx.lineWidth = Math.max(1, world.scale * 1.35);
      agentCtx.beginPath(); agentCtx.moveTo(last.x, last.y); agentCtx.lineTo(p.x, p.y); agentCtx.stroke();
      last = p;
    }
    agentCtx.globalAlpha = 1;
    disk(last.x, last.y, Math.max(1.8, 2.7 * world.scale), color, agentCtx);
  }
}
function drawRogueReveal(a, radius) {
  if (!clearOfCore(a, radius)) return;
  const monitored = overlapsMonitor(a, radius);
  if (!monitored && a.flash <= 0) return;
  if (monitored) {
    agentCtx.save();
    agentCtx.beginPath();
    for (const m of monitors) agentCtx.rect(m.x, m.y, m.size, m.size);
    agentCtx.clip();
  }
  const color = !monitored && reducedMotion.matches ? "#ff5353" : ROGUE_RED;
  disk(a.x, a.y, radius, color, agentCtx);
  if (monitored) agentCtx.restore();
}
function drawAgents() {
  agentCtx.clearRect(0, 0, world.w, world.h);
  drawMessages();
  for (const a of agents) {
    const r = agentRadius(), miss = a.missAge < .45;
    const pulse = miss ? Math.sin(Math.PI * a.missAge / .45) : 0;
    const size = r * (1 + (reducedMotion.matches ? .09 : .43) * pulse);
    const shade = Math.round(255 * (1 - pulse * .99));
    const color = miss ? "rgb(" + shade + "," + shade + "," + shade + ")" : "#fafafa";
    disk(a.x, a.y, size, color, agentCtx);
    if (a.rogue) drawRogueReveal(a, size);
    if (miss) {
      agentCtx.lineWidth = 1; agentCtx.strokeStyle = "#e5e5e5";
      agentCtx.beginPath(); agentCtx.arc(a.x, a.y, size + 1, 0, TAU);
      agentCtx.stroke();
    }
  }
  maskMonitorTags(agentCtx);
}
function maskMonitorTags(context) {
  if (!monitors.length) return;
  context.save();
  context.globalCompositeOperation = "destination-out";
  context.fillStyle = "#000";
  for (const m of monitors) if (m.size && m.tagPath) context.fill(m.tagPath);
  context.restore();
}
function ease(t) {
  const x = clamp(t, 0, 1);
  return x * x * (3 - 2 * x);
}

// Change the underlying scene at full white. Pause and tab visibility freeze the
// same clock that controls the wash, the title hold and the final capture.
function updateCard(seconds) {
  const next = world.phase === "next";
  const result = next || world.phase === "failed";
  const intro = world.phase === "intro";
  const livesCard = world.phase === "lives";
  const motion = !reducedMotion.matches;
  const age = world.phaseAge - (next ? CAPTURE_HOLD : 0);
  const rise = motion ? (result ? RESULT_RISE : ENTRY_RISE) : 0;
  const fade = motion ? CARD_FADE : 0;
  const departure = rise + fade + CARD_HOLD;
  const covered = departure + (motion ? EXIT_RISE : 0);
  const end = covered + (motion && livesCard ? FIELD_FADE : 0);

  if (next && age < rise) drawAgents();
  if (age >= end) {
    if (result) {
      startLevel(next ? world.level + 1 : world.level, true, next ? MAX_LIVES : world.lives);
      return 0;
    }
    if (intro) {
      world.phase = "lives";
      setCard("lives", world.lives === 1 ? "1 LIFE LEFT" : world.lives + " LIVES REMAINING");
      overlay.hidden = false;
      world.phaseAge = motion ? ENTRY_RISE : 0;
      wash.style.opacity = motion ? 1 : 0;
      return 0;
    }
    wash.style.opacity = 0;
    overlay.hidden = true;
    world.phase = "play"; world.phaseAge = 0;
    return age - end;
  }

  overlay.hidden = result && age < rise;
  if (next && !overlay.hidden) {
    const lift = motion ? .16 * (1 - ease((age - rise) / .24)) : 0;
    overlay.style.setProperty("--win-lift", lift + "em");
  }
  if (intro) overlay.dataset.scene = age < rise ? "arrival" : "intro";
  if (livesCard && age >= covered) overlay.dataset.scene = "reveal";
  let opacity = 0;
  if (motion && age >= 0) {
    if (age < rise) opacity = ease(age / rise);
    else if (age < rise + fade) opacity = 1 - ease((age - rise) / fade);
    else if (age >= covered) opacity = 1 - ease((age - covered) / FIELD_FADE);
    else if (age > departure) opacity = ease((age - departure) / (covered - departure));
  }
  wash.style.opacity = opacity;
  return 0;
}
function tick(seconds) {
  animateCatchCounter(seconds);
  const stopped = Math.min(seconds, hitStopRemaining);
  hitStopRemaining -= stopped;
  if (seconds > stopped) tickRound(seconds - stopped);
  updateShake(seconds);
  drawCaptureEffects(seconds);
}
function animateField(seconds, elapsed) {
  fieldClock -= seconds;
  if (fieldClock <= 0) moveMonitors(elapsed);
  simulate(Math.min(seconds, .07));
  if (fieldClock <= 0) { drawField(); fieldClock = 1 / 28; }
  drawAgents();
}
function tickRound(seconds) {
  if (world.phase === "mainmenu") return;
  world.phaseAge += seconds;
  if (world.phase === "gameover") {
    if (!reducedMotion.matches) animateField(seconds, world.elapsed + world.phaseAge);
    return;
  }
  world.penaltyAge += seconds;
  if (cardPhases.has(world.phase)) {
    seconds = updateCard(seconds);
    if (world.phase !== "play") return;
  }
  if (world.phase === "play") {
    world.elapsed = Math.min(ROUND_SECONDS - Math.min(ROUND_SECONDS, world.penalties), world.elapsed + seconds);
    if (world.elapsed + world.penalties >= ROUND_SECONDS) { finishRound(false); return; }
    animateField(seconds, world.elapsed);
    world.noteAge -= seconds;
    if (world.noteAge <= 0) note.classList.remove("visible");
  } else if (world.phase === "closing") {
    // Let the final miss and the timer finish their animation.
    for (const a of agents) a.missAge += seconds;
    drawAgents();
    if (world.phaseAge >= .45) finishRound(false);
  }
  drawClock();
}
function frame(timestamp) {
  const seconds = lastFrame ? (timestamp - lastFrame) / 1000 : 0;
  lastFrame = timestamp;
  if (!$("menu").open && !document.hidden) tick(seconds);
  requestAnimationFrame(frame);
}

function trackDustPointer(e) {
  if (!e.isPrimary || world.phase !== "play" || $("menu").open) return;
  dustPointer.x = e.clientX - shake.x; dustPointer.y = e.clientY - shake.y; dustPointer.active = true;
}
game.addEventListener("pointermove", e => {
  if (e.target === canvas || e.target === game) trackDustPointer(e);
  else dustPointer.active = false;
});
game.addEventListener("pointerleave", () => { dustPointer.active = false; });
game.addEventListener("pointercancel", () => { dustPointer.active = false; });
game.addEventListener("pointerup", e => { if (e.pointerType !== "mouse") dustPointer.active = false; });
game.addEventListener("pointerdown", e => {
  if (e.target !== canvas && e.target !== game) return;
  trackDustPointer(e);
  if (e.isPrimary && e.button === 0) checkAgent(e.clientX - shake.x, e.clientY - shake.y, e.pointerType !== "mouse");
});
function togglePause() {
  if (world.phase === "gameover" || world.phase === "mainmenu") return;
  dustPointer.active = false; lastFrame = 0;
  if ($("menu").open) $("menu").close();
  else $("menu").showModal();
}
$("pause").onclick = togglePause;
$("resume").onclick = togglePause;
$("menu").addEventListener("close", () => { lastFrame = 0; });
function restartGame() {
  setBoardStatus("");
  captureRings = [];
  impactCtx.clearRect(0, 0, world.w, world.h);
  updateShake(shake.duration);
  startLevel(1);
}
$("reset").onclick = restartGame;
$("restart-game").onclick = restartGame;
$("start-game").onclick = restartGame;
$("main-menu-button").onclick = showMainMenu;
function showMainMenu() {
  world.phase = "mainmenu";
  savedScoreKey = null;
  agents = []; monitors = []; messages = []; captureRings = []; catchGrains = [];
  drawField(); drawAgents(); drawCaptureEffects(0);
  setBoardStatus("");
  setCard("mainmenu", "White Circle Game");
  wash.style.opacity = 0;
  overlay.hidden = false;
  $("start-game").focus({preventScroll:true});
}
function setBoardStatus(message, removed = null) {
  removedScore = removed;
  $("board-status").textContent = message;
  $("undo-remove").hidden = !removed;
}
function renderLeaderboard() {
  const rows = $("score-rows");
  rows.replaceChildren();
  const scores = [];
  try {
    for (let i = 0; i < localStorage.length; i++) {
      const key = localStorage.key(i);
      if (!key?.startsWith(scorePrefix)) continue;
      let entry;
      try { entry = JSON.parse(localStorage.getItem(key)); } catch { continue; }
      if (typeof entry?.name !== "string" || !entry.name.trim() || !Number.isSafeInteger(entry.level) ||
          entry.level < 1 || !Number.isFinite(entry.time)) continue;
      scores.push({ ...entry, key });
    }
  } catch {
    $("board-message").textContent = "Scores are unavailable in this browser.";
    return;
  }
  scores.sort((a, b) => b.level - a.level || a.time - b.time || a.key.localeCompare(b.key));
  let rank = 0;
  for (const [i, score] of scores.entries()) {
    if (!i || scores[i - 1].level !== score.level) rank = i + 1;
    const row = rows.insertRow();
    row.dataset.key = score.key;
    row.classList.toggle("current-score", score.key === savedScoreKey);
    row.classList.toggle("leading-score", rank === 1);
    const rankNumber = document.createElement("span");
    rankNumber.className = "rank-number";
    rankNumber.textContent = rank;
    row.insertCell().append(rankNumber);
    row.insertCell().textContent = score.name;
    row.insertCell().textContent = score.level;
    const tools = $("row-tools").content.cloneNode(true);
    for (const button of tools.querySelectorAll("button")) {
      const label = (button.dataset.action === "rename" ? "Rename " : "Remove ") + score.name;
      button.setAttribute("aria-label", label);
      button.title = label;
    }
    row.insertCell().append(tools);
  }
  $("board-message").textContent = scores.length ? "" : "No scores yet.";
}
const renameDialog = $("rename-dialog"), renameInput = $("rename-input");
$("score-rows").addEventListener("click", event => {
  const button = event.target.closest("button[data-action]");
  if (!button) return;
  const key = button.closest("tr").dataset.key;
  try {
    const entry = JSON.parse(localStorage.getItem(key));
    if (!entry) { renderLeaderboard(); setBoardStatus("This entry was already removed."); return; }
    if (button.dataset.action === "rename") {
      editingKey = key;
      renameInput.value = entry.name;
      $("rename-status").textContent = "";
      renameDialog.showModal();
      renameInput.select();
      return;
    }
    localStorage.removeItem(key);
    if (key === savedScoreKey) $("score-status").textContent = "Score removed.";
    renderLeaderboard();
    setBoardStatus("Entry removed.", {key, entry});
    $("undo-remove").focus();
  } catch {
    setBoardStatus("Couldn’t update this entry.");
  }
});
$("cancel-rename").onclick = () => renameDialog.close();
renameDialog.addEventListener("close", () => {
  const row = Array.from($("score-rows").rows).find(row => row.dataset.key === editingKey);
  row?.querySelector("button").focus({preventScroll:true});
  editingKey = null;
});
$("rename-form").onsubmit = event => {
  event.preventDefault();
  const name = renameInput.value.trim();
  if (!name) { $("rename-status").textContent = "Enter a name."; renameInput.focus(); return; }
  try {
    const entry = JSON.parse(localStorage.getItem(editingKey));
    if (entry) {
      localStorage.setItem(editingKey, JSON.stringify({...entry, name}));
      setBoardStatus("Name updated.");
    } else {
      setBoardStatus("This entry was already removed.");
    }
    renderLeaderboard();
    renameDialog.close();
  } catch {
    $("rename-status").textContent = "Couldn’t save this name.";
  }
};
$("undo-remove").onclick = () => {
  if (!removedScore) return;
  const { key, entry } = removedScore;
  try {
    if (localStorage.getItem(key) === null) localStorage.setItem(key, JSON.stringify(entry));
    if (key === savedScoreKey) $("score-status").textContent = "Score saved.";
    renderLeaderboard();
    setBoardStatus("Entry restored.");
    Array.from($("score-rows").rows).find(row => row.dataset.key === key)?.querySelector("button").focus();
  } catch {
    setBoardStatus("Couldn’t restore this entry.", removedScore);
  }
};
function showLeaderboard() {
  if (world.phase !== "gameover" && world.phase !== "mainmenu") return;
  overlay.dataset.boardFrom = world.phase;
  $("back-to-result").textContent = world.phase === "mainmenu" ? "Back to menu" : "Back to result";
  renderLeaderboard();
  setCard("leaderboard", "LEADERBOARD");
  $("round-title").focus({ preventScroll: true });
}
$("view-board").onclick = showLeaderboard;
$("menu-leaderboard").onclick = showLeaderboard;
$("back-to-result").onclick = () => {
  if (world.phase === "mainmenu") {
    showMainMenu();
    $("menu-leaderboard").focus({preventScroll:true});
    return;
  }
  setCard("gameover", "GAME OVER");
  $("view-board").focus({ preventScroll: true });
};
$("score-form").onsubmit = event => {
  event.preventDefault();
  if (world.phase !== "gameover" || overlay.dataset.scene !== "gameover" || savedScoreKey) return;
  const input = $("player-name"), name = input.value.trim().slice(0, input.maxLength);
  if (!name) {
    $("score-status").textContent = "Enter your name to save your score.";
    input.focus();
    return;
  }
  try {
    const key = scorePrefix + crypto.randomUUID();
    localStorage.setItem(key, JSON.stringify({ name, level: world.level, time: Date.now() }));
    savedScoreKey = key;
  } catch {
    $("score-status").textContent = "Couldn’t save your score in this browser.";
    return;
  }
  $("score-form").hidden = true;
  $("score-status").textContent = "Score saved.";
  showLeaderboard();
};
window.addEventListener("storage", event => {
  if (overlay.dataset.scene === "leaderboard" && (!event.key || event.key.startsWith(scorePrefix))) renderLeaderboard();
});
let leavingFullscreenByButton = false;
async function toggleFullscreen() {
  try {
    if (document.fullscreenElement) {
      leavingFullscreenByButton = true;
      await document.exitFullscreen();
    } else await document.documentElement.requestFullscreen();
  } catch {
    leavingFullscreenByButton = false;
    $("announce").textContent = "Fullscreen is unavailable in this browser window.";
  }
}
$("fullscreen").hidden = !document.fullscreenEnabled;
$("fullscreen").onclick = toggleFullscreen;
document.addEventListener("fullscreenchange", () => {
  // Some browsers consume Escape themselves when they leave fullscreen.
  if (!document.fullscreenElement && !leavingFullscreenByButton && !$("menu").open) togglePause();
  leavingFullscreenByButton = false;
  const label = document.fullscreenElement ? "Exit fullscreen" : "Enter fullscreen";
  $("fullscreen").setAttribute("aria-label", label);
  $("fullscreen").title = label + " (F)";
});
document.addEventListener("keydown", e => {
  if (e.repeat || e.altKey || e.ctrlKey || e.metaKey || e.target.tagName === "INPUT" || renameDialog.open) return;
  if (e.key === "Escape" || (e.code === "Space" && e.target.tagName !== "BUTTON")) {
    if (world.phase === "mainmenu" || world.phase === "gameover") return;
    e.preventDefault(); togglePause();
  }
  if (e.code === "KeyF" && document.fullscreenEnabled) toggleFullscreen();
});
document.addEventListener("visibilitychange", () => { dustPointer.active = false; lastFrame = 0; });
window.addEventListener("blur", () => { dustPointer.active = false; });
window.addEventListener("resize", () => { resize(); drawField(); drawAgents(); drawCaptureEffects(0); });
if ("ResizeObserver" in window) {
  new ResizeObserver(() => { updateLogoZone(); layoutMonitors(); drawField(); drawAgents(); drawCaptureEffects(0); }).observe($("readout"));
}
// Local previews cover messaging through the last monitor motion unlock.
const preview = Number(new URLSearchParams(window.location.search).get("level"));
const lastUnlock = FIRST_MONITOR_LEVEL + MAX_MONITORS * 2 - 1;
resize();
if (Number.isInteger(preview) && preview >= 1 && preview <= lastUnlock) startLevel(preview);
else showMainMenu();
requestAnimationFrame(frame);
