-- Prove2me | solution 1 for LangtonsAnt.crossBwdChkS_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:27.731406+00:00
-- url     : https://prove2.me/submissions/9affaf21-f608-4cad-8ef7-aefc3cf79ef1

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes
import Theorems.hex_51.hex_70.Thm_LangtonsAnt_Block_OkQ_all_ps
import Theorems.hex_70.hex_23.Thm_LangtonsAnt_periodicChkS_sound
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

theorem Block.OkQ.col' (z : Cell) : b.c'.black.contains z = (run q τ).col z := by
  rw [← hb.stop]; rfl

theorem Block.OkQ.pos : b.c.pos = τ.pos := by
  rw [← hb.start]; rfl

theorem Block.OkQ.dir : b.c.dir = τ.dir := by
  rw [← hb.start]; rfl

theorem Block.OkQ.dir' : b.c'.dir = (run q τ).dir := by
  rw [← hb.stop]; rfl

end

/-! ### Stretches by several periods at a time -/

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

theorem solution {s sp : Int} (h : crossBwdChkS a b s sp = true) :
    CrossBackward a.lvl q τ s sp := by
  unfold crossBwdChkS at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hps := hb.all_ps h3
  refine ⟨?_, ?_, ?_, ?_, periodicChkS_sound hb h4, ?_⟩
  · have := of_decide_eq_true h1
    rw [hb.pos', hb.pos] at this
    exact this
  · have := of_decide_eq_true h2
    rw [hb.dir', hb.dir] at this
    exact this
  · intro i hi
    exact (of_decide_eq_true (hps i hi)).1
  · intro i hi
    exact (of_decide_eq_true (hps i hi)).2
  · intro z hz1 hz2
    have key := shiftChk_sound (f := fun z => b.c'.black.contains z) (g := fun z => b.c.black.contains z)
      (fun z hz => hb.blk' z (by rw [← hb.col' z]; exact hz))
      (fun z hz => hb.blk z (by rw [← hb.col z]; exact hz)) h5 z (decide_eq_true ⟨hz1, hz2⟩)
    show (run q τ).col z = τ.col (z + a.vec)
    rw [← hb.col' z, ← hb.col (z + a.vec)]
    exact key.symm

end
