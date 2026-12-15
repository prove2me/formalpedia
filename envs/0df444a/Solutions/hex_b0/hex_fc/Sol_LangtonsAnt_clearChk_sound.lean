-- Prove2me | solution 1 for LangtonsAnt.clearChk_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:32:03.424514+00:00
-- url     : https://prove2.me/submissions/bb335c72-9997-49d5-a0fe-4501ebeb075f

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList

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

theorem Block.Ok.pos' {b : Block} {τ : State} (hb : b.Ok τ) : b.c'.pos = (run P τ).pos := by
  rw [← hb.stop]; rfl

/-- A property of all cells of the list `ps` holds for the cells of the ant in the block. -/
theorem Block.Ok.all_ps {b : Block} {τ : State} (hb : b.Ok τ) {q : Cell → Bool}
    (h : b.ps.all q = true) : ∀ i, i < P → q (run i τ).pos = true := by
  intro i hi
  rw [List.all_eq_true] at h
  exact h _ (by rw [hb.ps]; exact mem_posList P τ i hi)

/-! ### The tests of the rules -/

/-! ### The certificate -/

/-! ### One stretch -/

/-! ### Families -/

/-! ### No stretch: a single state -/

/-! ### Two stretches -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {d : Drift} {b : Block} {τ : State} (hb : b.Ok τ) {s : Int}
    (h : clearChk d b.ps b.c'.pos s = true) : Clear d.lvl s P τ := by
  unfold clearChk at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    intro i hi
    by_cases e : i = P
    · rw [e, ← hb.pos']
      exact of_decide_eq_true h2
    · exact of_decide_eq_true (hb.all_ps h1 i (by omega))
  · right
    intro i hi
    by_cases e : i = P
    · rw [e, ← hb.pos']
      exact of_decide_eq_true h2
    · exact of_decide_eq_true (hb.all_ps h1 i (by omega))
