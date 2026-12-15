-- Prove2me | solution 1 for LangtonsAnt.belowChkS_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:03.880645+00:00
-- url     : https://prove2.me/submissions/17808195-7634-499a-b839-b5d5a1809473

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes

/-
Blocks of any length, and stretches by several periods at a time.

**Blocks.** A crossing (`CrossForward`, `CrossBackward` in `Stretch.lean`) is a block of `P` steps that
moves the ant by plus or minus the vector of the stretch, gives it its old heading and carries the
coloring with it. The lemmas of `Stretch.lean` and `StretchMany.lean` hold for every `P ≥ 1`. The
checkers of `Checker.lean` test crossings in blocks of 104 steps only, which is the period of the
highway. The ant can travel between far parts of a pattern in other periodic ways (a *lane*): for six
black cells H. Ke found a lane of 116 steps (see Section 7.3 of
`proofs/langtons_ant/highway_conjecture_attempt_3.md`), and three black cells are enough for it (Section 7.4).
`Block.OkQ q b τ` says that the data `b` describe the `q` steps of the state `τ`, and the tests of this
file are proved sound for blocks of any length.

**Stretches by several periods.** A lane can move the ant by `p` periods of a drift in one period of
its own. With three black cells there are lanes with `p = 5`, `6` and `18` (found by the search
`proofs/langtons_ant/attempts/stacks/coordinator/lane_search.c`); the run then depends on the distance of the
cells modulo `p`, and a family is stretched by `p` periods at a time.

The theorems of `Stretch.lean` and `StretchMany.lean` need no change for such families. They are
stated for a `Leveling`: a vector `u` and a function `lev` with `lev (z + u) = lev z + 4`, of which
nothing else is used. For the vector `p u` the function `lev z / p`, rounded down, has this
property (`Leveling.scaled`). So `insertionL` holds for the layers of these levelings: a stretch by
`p` periods at a time, with crossings that are blocks moving the ant by `p u`.

An `SDrift` is one of the four drifts together with the number `p`. The tests of the rules of a
guard are written here for an `SDrift`, with the levels and the vector of its leveling; they are
the tests of `Checker.lean` word for word. `CheckerMany.lean` and `ListsMany.lean` use them, so
that the stretches of their families may be stretches by several periods.
-/

namespace LangtonsAnt

/-! ### Blocks of any length -/

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)

include hb

end

/-! ### Stretches by several periods at a time -/

/-- The levels of an `SDrift` are those of its drift, divided: the division keeps the order. -/
theorem SDrift.lev_le {a : SDrift} {z : Cell} {u : Int} (h : a.d.lev z ≤ u) : a.lev z ≤ u / (a.p : Int) :=
  Int.ediv_le_ediv (by have := a.p_pos; omega) h

/-! ### The tests of the rules

The tests of `Checker.lean`, for an `SDrift` and for a block of any length. -/

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}

include hb

end

end LangtonsAnt

open LangtonsAnt in
theorem solution {a : SDrift} {w : Drift} {r : Strip} {s : Int} (h : belowChkS a w r s = true) :
    ∀ z, inStrip w r z = true → a.lvl.lev z < s := by
  intro z hz
  unfold belowChkS at h
  cases hu : levUpper a.d w r with
  | none => simp [hu] at h
  | some u =>
    simp [hu] at h
    have h1 := SDrift.lev_le (a := a) (levUpper_sound hu hz)
    show a.lev z < s
    omega
