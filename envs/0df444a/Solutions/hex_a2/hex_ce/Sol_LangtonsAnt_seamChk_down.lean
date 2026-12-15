-- Prove2me | solution 1 for LangtonsAnt.seamChk_down
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:23.856654+00:00
-- url     : https://prove2.me/submissions/1e6dcc74-9650-4f6e-a474-c3de950690ac

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_45.hex_fb.Thm_LangtonsAnt_periodicChk_sound

/-
A checker for guards (`proofs/langtons_ant/two_black_cells.md`, Section 4).

The guard program `proofs/langtons_ant/scripts/langton_guard.c` finds, for a base state and one or two stretches, a
guard in the sense of `Stretch.lean`, and can print it: the rules, with their seams, and the
block of the final certificate. This file defines a function that reads such a list and tests
every hypothesis of every rule, and proves: if the function returns `true`, every member of the
family reaches the highway. So the C program does not have to be trusted; what it prints is
checked.

The checker computes with a finite set of black cells (`Std.HashSet`). All statements "for all
cells of a level" are reduced to statements about the black cells of two states: if the black
cells of a level have black translates, and the black cells of the translated level come from
black cells, the two levels agree everywhere.
-/
import Std.Data.HashSet

namespace LangtonsAnt

/-! ### The computable ant -/

/-! ### Drifts -/

-- the proofs below never need the value of `P`; this keeps the elaborator from unfolding 104 steps

/-! ### Comparing two colorings on all cells -/

/-! ### A block, as the checker sees it -/

theorem Block.Ok.pos {b : Block} {τ : State} (hb : b.Ok τ) : b.c.pos = τ.pos := by
  rw [← hb.start]; rfl

/-! ### The tests of the rules -/

/-! ### The certificate -/

/-! ### One stretch -/

/-! ### Families -/

/-! ### No stretch: a single state -/

/-! ### Two stretches -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {s s' : Int} (hs : ¬ s ≤ s')
    (h : seamChk d b s s' = true) :
    (∀ z, s' ≤ d.lvl.lev z → d.lvl.lev z < s → τ.col z = τ.col (z - d.lvl.u)) ∧
    (d.lvl.lev τ.pos < s' ∨ s ≤ d.lvl.lev τ.pos) := by
  unfold seamChk at h
  rw [if_neg hs, Bool.and_eq_true] at h
  refine ⟨periodicChk_sound hb h.1, ?_⟩
  have := of_decide_eq_true h.2
  rw [hb.pos] at this
  exact this
