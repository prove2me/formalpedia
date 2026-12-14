-- Prove2me | solution 1 for FourCubes.Minimum.minimum_intersection_linear_shape
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:37:15.110087+00:00
-- url     : https://prove2.me/submissions/315e61d2-943b-4330-b56a-ef4bbd7c8c6e

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Theorems.hex_9d.hex_a6.Thm_FourCubes_Minimum_minimum_shifted_slice_fixes_intersection
import Theorems.hex_73.hex_fc.Thm_FourCubes_Minimum_minimum_surviving_monomial_shape

set_option autoImplicit false


section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial























































/-- A homogeneous intersection element of U-degree one has the common e
monomial times a linear form in the three shifted coordinates. -/
theorem _root_.solution {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) {d : Fin 7 → ℕ}
    (hhom : p.IsWeightedHomogeneous minimumVariableWeight d) (hU : d 6 = 1) :
    ∃ coeff : Fin 3 → K, includePoly p =
      (∏ i : Fin 6, includePoly (X (.inl i)) ^ d ⟨i.val, by omega⟩) *
        ∑ k : Fin 3, algebraMap K F (coeff k) * minimumShiftedCoordinate ω includePoly k := by
  classical
  let E := ∏ i : Fin 6, includePoly (X (.inl i)) ^ d ⟨i.val, by omega⟩
  let basis (k : Fin 3) := E * minimumShiftedCoordinate ω includePoly k
  have hspan : includePoly p ∈ Submodule.span K (Set.range basis) := by
    rw [← minimum_shifted_slice_fixes_intersection ω includePoly hinj hp, p.as_sum, map_sum]
    apply Submodule.sum_mem
    intro m hm
    rw [minimumShiftedSliceMap, aeval_monomial, Finsupp.prod_pow,
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hy : ∀ i : Fin 6, m (.inr (.inl i)) = 0
    · obtain ⟨he, k, hk⟩ := minimum_surviving_monomial_shape
        (hhom (mem_support_iff.mp hm)) hU hy
      simp_rw [he, hy, pow_zero, Finset.prod_const_one, one_mul]
      have hz : (∏ l : Fin 3, minimumShiftedCoordinate ω includePoly l ^
          m (.inr (.inr l))) = minimumShiftedCoordinate ω includePoly k := by
        simp_rw [hk]
        rw [Finset.prod_eq_single k]
        · simp
        · intro l _ hl
          simp [hl]
        · simp
      rw [hz]
      have hb : basis k ∈ Submodule.span K (Set.range basis) :=
        Submodule.subset_span (Set.mem_range_self k)
      simpa only [Algebra.smul_def, basis, E] using Submodule.smul_mem _ (p.coeff m) hb
    · push Not at hy
      obtain ⟨i, hi⟩ := hy
      have hzero : (∏ j : Fin 6, (0 : F) ^ m (.inr (.inl j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hzero, zero_mul, mul_zero, mul_zero]
      exact Submodule.zero_mem _
  obtain ⟨coeff, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hspan
  refine ⟨coeff, hc.symm.trans ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [Algebra.smul_def, basis, E, mul_left_comm]









section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum

end
