// Two-phase Rubik's Cube solver (Kociemba's method), written for the make.fun
// rubiks-cube-solver-01 bounty. Plain JavaScript in a .ts file (Node 22 type
// stripping runs it as-is). Deterministic: every search is bounded by counted
// nodes, never by the clock, and nothing here reads the time or a random source.
//
// Method outline:
//   Phase 1 brings the cube into the subgroup <U, D, R2, F2, L2, B2>: corner and
//   edge orientation solved and the four middle-slice edges in the slice. It is
//   searched with IDA* over the coordinates twist (3^7), flip (2^11) and slice
//   position (C(12,4)), guided by merged pruning tables (twist x slice,
//   flip x slice and twist x flip, built by breadth-first search at startup).
//   Phase 2 solves inside the subgroup with IDA* over corner permutation (8!),
//   edge permutation (8!) and slice permutation (4!), guided by two merged
//   pruning tables (corner-perm x slice-perm and edge-perm x slice-perm).
//   Phase-1 solutions are enumerated by increasing length; each one is finished
//   with an optimal phase 2 under a cap that only accepts totals beating the
//   incumbent, and the whole search runs on all three axis choices of the
//   subgroup (UD, RL, FB) by conjugating the cube with whole-cube rotations.
//   A fixed per-cube node budget bounds the work, so two runs agree byte for
//   byte on any machine.

// ---------------------------------------------------------------------------
// Notation: the competition's cubie model. Corners URF, UFL, ULB, UBR, DFR,
// DLF, DBL, DRB; edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR; faces
// U, R, F, D, L, B. A move number is face * 3 + power (0 quarter clockwise,
// 1 half, 2 quarter counter-clockwise), the half-turn metric.
// ---------------------------------------------------------------------------

const FACES = 'URFDLB';

const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six clockwise quarter turns as cubie permutations and orientation
// changes (the competition's move definitions).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

function identityCubie() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// The product a ∘ b: apply b's rearrangement first, then a's, in the cubie
// convention of the competition's model (new.cp[i] = a.cp[b.cp[i]], with
// orientations added through the same index).
function cubieMultiply(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const f = b.cp[i]; cp[i] = a.cp[f]; co[i] = (a.co[f] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const f = b.ep[i]; ep[i] = a.ep[f]; eo[i] = (a.eo[f] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

function cubieInverse(a) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[a.cp[i]] = i; co[a.cp[i]] = (3 - a.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[a.ep[i]] = i; eo[a.ep[i]] = a.eo[i]; }
  return { cp, co, ep, eo };
}

// The 18 moves as cubies, and each move's inverse move number.
const MOVE_CUBIE = [];
for (let f = 0; f < 6; f++) {
  let cur = identityCubie();
  for (let p = 0; p < 3; p++) {
    cur = cubieMultiply(cur, BASIC[f]);
    MOVE_CUBIE.push(cur);
  }
}
const invMoveNum = (m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3];

// A facelet string (54 letters, faces U R F D L B) as a cubie cube, or null.
export function fromFacelets(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const primary = s[CORNER_FACELET[i][ori]];
    const c1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let c = 0; c < 8; c++) {
      if (CORNER_COLOR[c][0] === primary && CORNER_COLOR[c][1] === c1 && CORNER_COLOR[c][2] === c2) { j = c; break; }
    }
    if (j < 0) return null;
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = -1, o = 0;
    for (let e = 0; e < 12; e++) if (EDGE_COLOR[e][0] === a && EDGE_COLOR[e][1] === b) { j = e; break; }
    if (j < 0) {
      for (let e = 0; e < 12; e++) if (EDGE_COLOR[e][0] === b && EDGE_COLOR[e][1] === a) { j = e; o = 1; break; }
    }
    if (j < 0) return null;
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

export function cubieIsSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

export function applyMoves(c, moves) {
  let out = { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
  for (const m of moves) out = cubieMultiply(out, MOVE_CUBIE[m]);
  return out;
}

// ---------------------------------------------------------------------------
// Coordinates. Each is a bijection onto its range, decoded through a
// representative cubie when move tables are generated.
// ---------------------------------------------------------------------------

const binom = (n, k) => {
  if (k < 0 || n < k || n < 0) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
};

function twistOf(co) { let x = 0; for (let i = 0; i < 7; i++) x = x * 3 + co[i]; return x; }
function flipOf(eo) { let x = 0; for (let i = 0; i < 11; i++) x = x * 2 + eo[i]; return x; }

function sliceOf(ep) {
  const q = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) q.push(i);
  return binom(q[0], 1) + binom(q[1], 2) + binom(q[2], 3) + binom(q[3], 4);
}
const SLICE_GOAL = 494; // slice edges in positions 8, 9, 10, 11

function permIndex(p, n) {
  let x = 0;
  for (let i = 0; i < n - 1; i++) {
    let k = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) k++;
    x = x * (n - i) + k;
  }
  return x;
}
function permFromIndex(x, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  const facts = [1, 1, 2, 6, 24, 120, 720, 5040];
  for (let i = 0; i < n; i++) {
    const f = facts[n - 1 - i];
    const k = (x / f) | 0;
    x -= k * f;
    p[i] = avail[k];
    avail.splice(k, 1);
  }
  return p;
}

const cornerPermOf = (cp) => permIndex(cp, 8);
const edgePermOf = (ep) => permIndex(ep.slice(0, 8), 8);
const slicePermOf = (ep) => permIndex([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4);

function twistRep(x) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = x % 3; sum += co[i]; x = (x / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipRep(x) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = x % 2; sum += eo[i]; x = (x / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
function sliceRep(x) {
  // Colex decode: the four slice-edge positions, ascending.
  const pos = [0, 0, 0, 0];
  let q = 11;
  for (let k = 4; k >= 1; k--) {
    while (binom(q, k) > x) q--;
    pos[k - 1] = q;
    x -= binom(q, k);
    q--;
  }
  const inSlice = new Set(pos);
  const ep = new Array(12);
  let se = 8, ne = 0;
  for (let i = 0; i < 12; i++) ep[i] = inSlice.has(i) ? se++ : ne++;
  return ep;
}

// ---------------------------------------------------------------------------
// Move tables (coordinate transitions) and pruning tables, built once.
// ---------------------------------------------------------------------------

let twistMove, flipMove, sliceMove, cpermMove, epermMove, spermMove;
let pruneTS, pruneFS, pruneTF, pruneCS, pruneES;
const ALL_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2

function buildTables() {
  twistMove = new Int16Array(2187 * 18);
  flipMove = new Int16Array(2048 * 18);
  sliceMove = new Int16Array(495 * 18);
  cpermMove = new Int32Array(40320 * 18);
  epermMove = new Int32Array(40320 * 18);
  spermMove = new Int16Array(24 * 18);

  for (let x = 0; x < 2187; x++) {
    const co = twistRep(x);
    for (let m = 0; m < 18; m++) {
      const M = MOVE_CUBIE[m], nc = new Array(8);
      for (let i = 0; i < 8; i++) nc[i] = (co[M.cp[i]] + M.co[i]) % 3;
      twistMove[x * 18 + m] = twistOf(nc);
    }
  }
  for (let x = 0; x < 2048; x++) {
    const eo = flipRep(x);
    for (let m = 0; m < 18; m++) {
      const M = MOVE_CUBIE[m], ne = new Array(12);
      for (let i = 0; i < 12; i++) ne[i] = (eo[M.ep[i]] + M.eo[i]) % 2;
      flipMove[x * 18 + m] = flipOf(ne);
    }
  }
  for (let x = 0; x < 495; x++) {
    const ep = sliceRep(x);
    for (let m = 0; m < 18; m++) {
      const M = MOVE_CUBIE[m], np = new Array(12);
      for (let i = 0; i < 12; i++) np[i] = ep[M.ep[i]];
      sliceMove[x * 18 + m] = sliceOf(np);
    }
  }
  for (let x = 0; x < 40320; x++) {
    const cp = permFromIndex(x, 8);
    for (let m = 0; m < 18; m++) {
      const M = MOVE_CUBIE[m], np = new Array(8);
      for (let i = 0; i < 8; i++) np[i] = cp[M.cp[i]];
      cpermMove[x * 18 + m] = permIndex(np, 8);
    }
  }
  for (let x = 0; x < 40320; x++) {
    const head = permFromIndex(x, 8);
    const ep = head.concat([8, 9, 10, 11]);
    for (let m = 0; m < 18; m++) {
      const M = MOVE_CUBIE[m], np = new Array(12);
      for (let i = 0; i < 12; i++) np[i] = ep[M.ep[i]];
      epermMove[x * 18 + m] = permIndex(np.slice(0, 8), 8);
    }
  }
  for (let x = 0; x < 24; x++) {
    const tail = permFromIndex(x, 4);
    const ep = [0, 1, 2, 3, 4, 5, 6, 7, tail[0] + 8, tail[1] + 8, tail[2] + 8, tail[3] + 8];
    for (let m = 0; m < 18; m++) {
      const M = MOVE_CUBIE[m], np = new Array(12);
      for (let i = 0; i < 12; i++) np[i] = ep[M.ep[i]];
      spermMove[x * 18 + m] = permIndex([np[8] - 8, np[9] - 8, np[10] - 8, np[11] - 8], 4);
    }
  }

  pruneTS = bfsPair(twistMove, 2187, sliceMove, 495, ALL_MOVES, 0, SLICE_GOAL);
  pruneFS = bfsPair(flipMove, 2048, sliceMove, 495, ALL_MOVES, 0, SLICE_GOAL);
  pruneTF = bfsPair(twistMove, 2187, flipMove, 2048, ALL_MOVES, 0, 0);
  pruneCS = bfsPair(cpermMove, 40320, spermMove, 24, P2_MOVES, 0, 0);
  pruneES = bfsPair(epermMove, 40320, spermMove, 24, P2_MOVES, 0, 0);
}

// Breadth-first distances over a product of two coordinates.
function bfsPair(tA, sizeA, tB, sizeB, moves, startA, startB) {
  const table = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let qh = 0, qt = 0;
  const start = startA * sizeB + startB;
  table[start] = 0;
  queue[qt++] = start;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / sizeB) | 0, b = cur - a * sizeB;
    const d = table[cur] + 1;
    const aRow = a * 18, bRow = b * 18;
    for (let mi = 0; mi < moves.length; mi++) {
      const m = moves[mi];
      const nidx = tA[aRow + m] * sizeB + tB[bRow + m];
      if (table[nidx] === 255) { table[nidx] = d; queue[qt++] = nidx; }
    }
  }
  return table;
}

// ---------------------------------------------------------------------------
// Whole-cube rotations, for the three axis choices of phase 1. A rotation is
// a signed permutation of the coordinate axes with determinant +1, given as a
// map on (x, y, z) direction vectors. The rotation cubie is derived from the
// geometry: each cubie's position and primary-colour direction are tracked
// through the map.
// ---------------------------------------------------------------------------

const CPOS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EPOS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]]; // U R F D L B
const CN = CORNER_FACELET.map((tri) => tri.map((idx) => FACE_NORMAL[(idx / 9) | 0]));
const EN = EDGE_FACELET.map((duo) => duo.map((idx) => FACE_NORMAL[(idx / 9) | 0]));
const vecEq = (a, b) => a[0] === b[0] && a[1] === b[1] && a[2] === b[2];

function rotationCubie(rho) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let p = -1;
    for (let j = 0; j < 8; j++) if (vecEq(rho(CPOS[j]), CPOS[i])) { p = j; break; }
    cp[i] = p;
    const target = rho(CN[p][0]);
    co[i] = CN[i].findIndex((n) => vecEq(n, target));
  }
  for (let i = 0; i < 12; i++) {
    let p = -1;
    for (let j = 0; j < 12; j++) if (vecEq(rho(EPOS[j]), EPOS[i])) { p = j; break; }
    ep[i] = p;
    const target = rho(EN[p][0]);
    eo[i] = EN[i].findIndex((n) => vecEq(n, target));
  }
  return { cp, co, ep, eo };
}

function invertRho(rho) {
  // rho is an orthogonal signed permutation; its inverse is its transpose.
  const cols = [rho([1, 0, 0]), rho([0, 1, 0]), rho([0, 0, 1])];
  return (v) => [
    cols[0][0] * v[0] + cols[0][1] * v[1] + cols[0][2] * v[2],
    cols[1][0] * v[0] + cols[1][1] * v[1] + cols[1][2] * v[2],
    cols[2][0] * v[0] + cols[2][1] * v[1] + cols[2][2] * v[2],
  ];
}

// Axis 1: the RL axis (old R becomes U). Axis 2: the FB axis (old F becomes U).
const RHOS = [
  null,
  (v) => [-v[1], v[0], v[2]],
  (v) => [v[0], v[2], -v[1]],
];
const ROT = [null, null, null];       // rotation cubies per axis
const ROT_INV = [null, null, null];   // their inverses
const FACE_BACK = [null, null, null]; // rotated-frame face -> original face
for (let axis = 1; axis <= 2; axis++) {
  ROT[axis] = rotationCubie(RHOS[axis]);
  ROT_INV[axis] = cubieInverse(ROT[axis]);
  const rhoInv = invertRho(RHOS[axis]);
  FACE_BACK[axis] = [0, 1, 2, 3, 4, 5].map((f) => {
    const target = rhoInv(FACE_NORMAL[f]);
    return FACE_NORMAL.findIndex((n) => vecEq(n, target));
  });
}

// ---------------------------------------------------------------------------
// The search. Shared state: a working cubie that phase 1 mutates along its
// path (moves applied and undone), the incumbent solution, and the node
// counter that bounds all work.
// ---------------------------------------------------------------------------

const NODE_BUDGET_PER_CUBE = 7200000;
const D1_NODE_SHARE = 450000;   // most nodes one phase-1 depth may spend per configuration
const D1_ATTEMPTS = 400;        // most phase-2 searches one phase-1 depth may start per configuration
const BUDGET_HIT = { budget: true };
const FOUND_FIRST = { found: true };
const D1_SKIP = { d1skip: true };

let nodes = 0, nodeCap = 0, d1NodeCap = 0, d1AttemptsLeft = 0;
let bestLen = 99, bestMoves = null, stopAtFirst = false;
let curAxis = 0, curInv = false, bestAxis = 0, bestInv = false;
let workCubie = null;
const p1Path = new Int32Array(20);
const p2Path = new Int32Array(32);
let foundLen2 = -1;

const _tcp = new Array(8), _tco = new Array(8), _tep = new Array(12), _teo = new Array(12);
function applyInPlace(c, M) {
  // Orientation sums are tiny (co sums to at most 4, eo to at most 2), so the
  // modular reductions are a conditional subtract and an xor, not divisions.
  for (let i = 0; i < 8; i++) { const f = M.cp[i]; _tcp[i] = c.cp[f]; const s = c.co[f] + M.co[i]; _tco[i] = s >= 3 ? s - 3 : s; }
  for (let i = 0; i < 12; i++) { const f = M.ep[i]; _tep[i] = c.ep[f]; _teo[i] = c.eo[f] ^ M.eo[i]; }
  for (let i = 0; i < 8; i++) { c.cp[i] = _tcp[i]; c.co[i] = _tco[i]; }
  for (let i = 0; i < 12; i++) { c.ep[i] = _tep[i]; c.eo[i] = _teo[i]; }
}

function dfs2(cp, ep, sp, depth, lastFace, ply) {
  if (++nodes > nodeCap) throw BUDGET_HIT;
  if (cp === 0 && ep === 0 && sp === 0) { foundLen2 = ply; return true; }
  if (depth === 0) return false;
  const h = Math.max(pruneCS[cp * 24 + sp], pruneES[ep * 24 + sp]);
  if (h > depth) return false;
  const cRow = cp * 18, eRow = ep * 18, sRow = sp * 18;
  for (let mi = 0; mi < P2_MOVES.length; mi++) {
    const m = P2_MOVES[mi];
    const f = (m / 3) | 0;
    if (f === lastFace || f + 3 === lastFace) continue;
    p2Path[ply] = m;
    if (dfs2(cpermMove[cRow + m], epermMove[eRow + m], spermMove[sRow + m], depth - 1, f, ply + 1)) return true;
  }
  return false;
}

function phase2Solve(cp, ep, sp, limit) {
  const lb = Math.max(pruneCS[cp * 24 + sp], pruneES[ep * 24 + sp]);
  for (let d = lb; d <= limit; d++) {
    foundLen2 = -1;
    if (dfs2(cp, ep, sp, d, -1, 0)) return foundLen2;
  }
  return -1;
}

function phase1Goal(d1) {
  phase1Goal.count++;
  const cp = cornerPermOf(workCubie.cp);
  const ep = edgePermOf(workCubie.ep);
  const sp = slicePermOf(workCubie.ep);
  const lb2 = Math.max(pruneCS[cp * 24 + sp], pruneES[ep * 24 + sp]);
  if (d1 + lb2 >= bestLen) return;
  if (d1AttemptsLeft <= 0) throw D1_SKIP;
  d1AttemptsLeft--;
  let limit = bestLen - d1 - 1;
  if (limit > 30) limit = 30;
  const d2 = phase2Solve(cp, ep, sp, limit);
  if (d2 < 0) return;
  const total = d1 + d2;
  if (total < bestLen) {
    bestLen = total;
    bestAxis = curAxis; bestInv = curInv;
    bestMoves = [];
    for (let i = 0; i < d1; i++) bestMoves.push(p1Path[i]);
    for (let i = 0; i < d2; i++) bestMoves.push(p2Path[i]);
    if (stopAtFirst) throw FOUND_FIRST;
  }
}
phase1Goal.count = 0;

function dfs1(twist, flip, slice, depth, lastFace, ply) {
  if (++nodes > nodeCap) throw BUDGET_HIT;
  if (nodes > d1NodeCap) throw D1_SKIP;
  if (depth === 0) {
    if (twist === 0 && flip === 0 && slice === SLICE_GOAL) phase1Goal(ply);
    return;
  }
  const h = Math.max(pruneTS[twist * 495 + slice], pruneFS[flip * 495 + slice], pruneTF[twist * 2048 + flip]);
  if (h > depth) return;
  const tRow = twist * 18, fRow = flip * 18, sRow = slice * 18;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace || f + 3 === lastFace) continue;
    p1Path[ply] = m;
    applyInPlace(workCubie, MOVE_CUBIE[m]);
    dfs1(twistMove[tRow + m], flipMove[fRow + m], sliceMove[sRow + m], depth - 1, f, ply + 1);
    applyInPlace(workCubie, MOVE_CUBIE[invMoveNum(m)]);
  }
}

// One configuration: a fixed axis choice on the cube or on its inverse.
// Explores phase-1 depths upward, each depth under its own node and attempt
// shares so no single depth can starve the rest of the search.
function solveConfig(frameCubie, cap, maxD1) {
  nodeCap = cap;
  const stat = { startNodes: nodes, budgetHit: false, goals: 0, d1Done: -1 };
  solveConfig.lastStat = stat;
  const twist = twistOf(frameCubie.co), flip = flipOf(frameCubie.eo), slice = sliceOf(frameCubie.ep);
  const lb1 = Math.max(pruneTS[twist * 495 + slice], pruneFS[flip * 495 + slice], pruneTF[twist * 2048 + flip]);
  const goalBase = phase1Goal.count;
  for (let d1 = lb1; d1 <= maxD1; d1++) {
    if (d1 >= bestLen || nodes >= nodeCap) break;
    // Fresh working copy per depth: an abandoned depth (budget or share
    // exceptions unwind the recursion) can leave the shared cubie mid-path.
    workCubie = { cp: frameCubie.cp.slice(), co: frameCubie.co.slice(), ep: frameCubie.ep.slice(), eo: frameCubie.eo.slice() };
    d1NodeCap = Math.min(nodeCap, nodes + D1_NODE_SHARE);
    d1AttemptsLeft = D1_ATTEMPTS;
    try {
      dfs1(twist, flip, slice, d1, -1, 0);
      stat.d1Done = d1;
    } catch (e) {
      if (e === D1_SKIP) { stat.d1Done = d1; continue; }
      if (e === BUDGET_HIT) { stat.budgetHit = true; break; }
      if (e === FOUND_FIRST) break;
      throw e;
    }
    if (bestLen <= 14) break;
  }
  stat.nodesUsed = nodes - stat.startNodes;
  stat.goals = phase1Goal.count - goalBase;
}

// Merge adjacent turns of one face (the phase boundary often allows it).
function simplify(moves) {
  const stack = [];
  for (const m of moves) {
    const f = (m / 3) | 0, q = [1, 2, 3][m % 3];
    if (stack.length && stack[stack.length - 1][0] === f) {
      const nq = (stack[stack.length - 1][1] + q) % 4;
      if (nq === 0) stack.pop(); else stack[stack.length - 1][1] = nq;
    } else stack.push([f, q]);
  }
  return stack.map(([f, q]) => f * 3 + (q === 1 ? 0 : q === 2 ? 1 : 2));
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

let tablesReady = false;
export function initTables() {
  if (!tablesReady) { buildTables(); tablesReady = true; }
}

// Solve one facelet string; returns the move string ('' when no solution was
// found, which the format accepts but scores nothing).
export function solveFacelets(facelets) {
  initTables();
  _stats.axes = [];
  const cubie = fromFacelets(facelets);
  if (cubie === null) return '';
  if (cubieIsSolved(cubie)) return '';

  // Six configurations: the three phase-1 axes, each on the cube and on its
  // inverse (a solution of the inverse, inverted back, solves the cube).
  bestLen = 99; bestMoves = null; stopAtFirst = false;
  bestAxis = 0; bestInv = false;
  nodes = 0;
  const inverse = cubieInverse(cubie);
  let cfg = 0;
  for (let axis = 0; axis <= 2; axis++) {
    for (let inv = 0; inv <= 1; inv++) {
      cfg++;
      curAxis = axis; curInv = inv === 1;
      const cap = Math.floor((NODE_BUDGET_PER_CUBE * cfg) / 6);
      const base = curInv ? inverse : cubie;
      const frame = axis === 0 ? base : cubieMultiply(cubieMultiply(ROT_INV[axis], base), ROT[axis]);
      solveConfig(frame, cap, 12);
      _stats.axes.push({ cfg, axis, inv: curInv, ...(solveConfig.lastStat || {}), bestAfter: bestLen });
      if (bestLen <= 14) break;
    }
    if (bestLen <= 14) break;
  }
  if (bestMoves === null) {
    // Fallback (never expected): an unbounded first-solution search on the
    // natural configuration, so every valid cube still gets an answer.
    stopAtFirst = true;
    bestLen = 99;
    curAxis = 0; curInv = false;
    d1NodeCap = Number.MAX_SAFE_INTEGER;
    solveConfig(cubie, Number.MAX_SAFE_INTEGER, 14);
    stopAtFirst = false;
  }
  if (bestMoves === null) return '';
  let moves = bestMoves;
  if (bestAxis !== 0) {
    const back = FACE_BACK[bestAxis];
    moves = moves.map((m) => back[(m / 3) | 0] * 3 + (m % 3));
  }
  if (bestInv) moves = moves.slice().reverse().map(invMoveNum);
  moves = simplify(moves);
  if (!cubieIsSolved(applyMoves(cubie, moves))) {
    // Defensive: a wrong candidate must never be written out. Retry plainly.
    stopAtFirst = true;
    bestLen = 99; bestMoves = null;
    curAxis = 0; curInv = false;
    d1NodeCap = Number.MAX_SAFE_INTEGER;
    solveConfig(cubie, Number.MAX_SAFE_INTEGER, 14);
    stopAtFirst = false;
    if (bestMoves === null) return '';
    moves = simplify(bestMoves);
    if (!cubieIsSolved(applyMoves(cubie, moves))) return '';
  }
  return moves.map(moveName).join(' ');
}

// Exposed for the development test harness only; the entry never uses this.
export const _stats = { axes: [] };
export const _internals = {
  MOVE_CUBIE, cubieMultiply, cubieInverse, identityCubie,
  twistOf, flipOf, sliceOf, cornerPermOf, edgePermOf, slicePermOf,
  twistRep, flipRep, sliceRep, permIndex, permFromIndex,
  RHOS, ROT, ROT_INV, FACE_BACK, rotationCubie, P2_MOVES,
  tables: () => ({ twistMove, flipMove, sliceMove, cpermMove, epermMove, spermMove, pruneTS, pruneFS, pruneTF, pruneCS, pruneES }),
};
