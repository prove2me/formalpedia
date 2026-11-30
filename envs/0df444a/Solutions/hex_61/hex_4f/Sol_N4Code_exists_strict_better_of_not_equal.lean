-- Prove2me | solution 1 for N4Code.exists_strict_better_of_not_equal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:53.992831+00:00
-- url     : https://prove2.me/submissions/d54c64e3-56c9-4605-a76f-a56261e23dae

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} {D C : Code n}
    (hge : UniversalBetter D C) (hne : ¬ UniversalEqual D C) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ lambda D ε > lambda C ε := by
  have hne' : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ lambda D ε ≠ lambda C ε := by
    by_contra h
    apply hne
    intro ε hε0 hε1
    by_contra hneq
    exact h ⟨ε, hε0, hε1, hneq⟩
  rcases hne' with ⟨ε, hε0, hε1, hneε⟩
  refine ⟨ε, hε0, hε1, ?_⟩
  exact lt_of_le_of_ne (hge ε hε0 hε1) hneε.symm
end N4Code
