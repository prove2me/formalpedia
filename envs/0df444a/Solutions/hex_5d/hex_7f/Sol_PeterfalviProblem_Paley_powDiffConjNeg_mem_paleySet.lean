-- Prove2me | solution 1 for PeterfalviProblem.Paley.powDiffConjNeg_mem_paleySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:04.901702+00:00
-- url     : https://prove2.me/submissions/7d81af25-2be8-4590-90e8-a16ce58268df

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_a9.hex_37.Thm_PeterfalviProblem_Paley_isSquare_or_isSquare_neg
import Theorems.hex_60.hex_b9.Thm_PeterfalviProblem_Paley_powDiff_ne_zero
import Theorems.hex_98.hex_37.Thm_PeterfalviProblem_Paley_powDiffConjNeg_add_one
section
namespace PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
section PowDiff
variable {E : ℕ}
section Conjugation
private theorem isSquare_pow_mul_inv {x y : F} (hx : IsSquare x) (hy : IsSquare y) (n : ℕ) :
    IsSquare (x ^ n * y⁻¹) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s ^ n * t⁻¹, ?_⟩
  rw [hs, ht, mul_pow, mul_inv]
  ring
end Conjugation
end PowDiff
end PeterfalviProblem.Paley
end

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}
namespace PeterfalviProblem.Paley
theorem _root_.solution [Fintype F] (h2 : ringChar F ≠ 2)
    (h4 : Fintype.card F % 4 = 3)
    (hcube : ∀ z : F, z ^ (E * E * E) = z) {a : F} (ha : a ∈ paleySet F)
    (hsq : ¬ IsSquare (powDiff E a)) : powDiffConjNeg E a ∈ paleySet F := by
  obtain ⟨ha0, hasq, ha1, ha1sq⟩ := ha
  have hw : powDiff E a ≠ 0 := powDiff_ne_zero hcube a
  have hnegsq : IsSquare (-powDiff E a) :=
    (isSquare_or_isSquare_neg h2 h4 hw).resolve_left hsq
  have hinv : ∀ x : F, x * (powDiff E a)⁻¹ = -(x * (-powDiff E a)⁻¹) := by
    intro x
    rw [← neg_inv]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [powDiffConjNeg]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha1)) (inv_ne_zero hw)
  · have : powDiffConjNeg E a = (a + 1) ^ E * (-powDiff E a)⁻¹ := by
      rw [powDiffConjNeg, neg_mul, hinv ((a + 1) ^ E), neg_neg]
    rw [this]
    exact isSquare_pow_mul_inv ha1sq hnegsq E
  · rw [powDiffConjNeg_add_one hcube]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha0)) (inv_ne_zero hw)
  · have : powDiffConjNeg E a + 1 = a ^ E * (-powDiff E a)⁻¹ := by
      rw [powDiffConjNeg_add_one hcube, neg_mul, hinv (a ^ E), neg_neg]
    rw [this]
    exact isSquare_pow_mul_inv hasq hnegsq E
end PeterfalviProblem.Paley
