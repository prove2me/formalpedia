-- Prove2me | solution 1 for PeterfalviProblem.Paley.exists_paley_collision_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:53.269537+00:00
-- url     : https://prove2.me/submissions/d8620448-6370-423f-a3f5-da5f230c9360

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_db.hex_52.Thm_PeterfalviProblem_Paley_pow_injective_of_cube
import Theorems.hex_60.hex_b9.Thm_PeterfalviProblem_Paley_powDiff_ne_zero
import Theorems.hex_82.hex_05.Thm_PeterfalviProblem_Paley_powDiff_powDiffConj
import Theorems.hex_84.hex_66.Thm_PeterfalviProblem_Paley_powDiff_powDiffConjNeg
import Theorems.hex_c4.hex_81.Thm_PeterfalviProblem_Paley_powDiffConj_mem_paleySet
import Theorems.hex_5d.hex_7f.Thm_PeterfalviProblem_Paley_powDiffConjNeg_mem_paleySet

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}
namespace PeterfalviProblem.Paley
theorem _root_.solution [Fintype F] (h2 : ringChar F ≠ 2)
    (h4 : Fintype.card F % 4 = 3)
    (hE : Odd E) (hcube : ∀ z : F, z ^ (E * E * E) = z) {a b : F} (ha : a ∈ paleySet F)
    (hb : b ∈ paleySet F) (hab : a ≠ b) (hval : powDiff E a = powDiff E b) :
    ∃ c ∈ paleySet F, ∃ d ∈ paleySet F, c ≠ d ∧ powDiff (E * E) c = powDiff (E * E) d := by
  have hw : powDiff E a ≠ 0 := powDiff_ne_zero hcube a
  have hwinv : (powDiff E a)⁻¹ ≠ 0 := inv_ne_zero hw
  by_cases hsq : IsSquare (powDiff E a)
  · refine ⟨powDiffConj E a, powDiffConj_mem_paleySet hcube ha hsq, powDiffConj E b,
      powDiffConj_mem_paleySet hcube hb (hval ▸ hsq), ?_, ?_⟩
    · simp only [powDiffConj, ← hval]
      intro h
      exact hab (pow_injective_of_cube hcube (mul_right_cancel₀ hwinv h))
    · rw [powDiff_powDiffConj hcube, powDiff_powDiffConj hcube, hval]
  · refine ⟨powDiffConjNeg E a, powDiffConjNeg_mem_paleySet h2 h4 hcube ha hsq,
      powDiffConjNeg E b, powDiffConjNeg_mem_paleySet h2 h4 hcube hb (hval ▸ hsq), ?_, ?_⟩
    · simp only [powDiffConjNeg, ← hval]
      intro h
      have h' : (a + 1) ^ E = (b + 1) ^ E := by
        have := mul_right_cancel₀ hwinv h
        linear_combination -this
      have := pow_injective_of_cube hcube h'
      exact hab (by linear_combination this)
    · rw [powDiff_powDiffConjNeg hE hcube, powDiff_powDiffConjNeg hE hcube, hval]
end PeterfalviProblem.Paley
