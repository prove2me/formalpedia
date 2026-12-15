-- Prove2me | solution 1 for LangtonsAnt.periodicChkS_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:28.098184+00:00
-- url     : https://prove2.me/submissions/4c7b3596-f365-43a5-893d-7c99051e4ef5

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
import Theorems.hex_71.hex_f8.Thm_LangtonsAnt_shiftChk_sound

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

theorem Block.OkQ.col (z : Cell) : b.c.black.contains z = τ.col z := by
  rw [← hb.start]; rfl

end

/-! ### Stretches by several periods at a time -/

theorem SDrift.lev_add_vec (a : SDrift) (z : Cell) : a.lev (z + a.vec) = a.lev z + 4 := a.lvl.lev_add z

/-! ### The tests of the rules

The tests of `Checker.lean`, for an `SDrift` and for a block of any length. -/

section

variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}

include hb

end

end LangtonsAnt

section
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ) {a : SDrift}
include hb

theorem solution {lo hi : Int} (h : periodicChkS a b lo hi = true) :
    ∀ z, lo ≤ a.lvl.lev z → a.lvl.lev z < hi → τ.col z = τ.col (z - a.lvl.u) := by
  intro z h1 h2
  have key := shiftChk_sound (f := fun z => b.c.black.contains z) (g := fun z => b.c.black.contains z)
    (fun z hz => hb.blk z (by rw [← hb.col z]; exact hz))
    (fun z hz => hb.blk z (by rw [← hb.col z]; exact hz)) h (z - a.vec)
    (by
      have e : a.lev (z - a.vec) + 4 = a.lev z := by
        have := a.lev_add_vec (z - a.vec)
        rw [Cell.sub_add_cancel] at this
        omega
      rw [e]
      exact decide_eq_true ⟨h1, h2⟩)
  rw [Cell.sub_add_cancel] at key
  show τ.col z = τ.col (z - a.vec)
  rw [← hb.col z, ← hb.col (z - a.vec)]
  exact key

end
