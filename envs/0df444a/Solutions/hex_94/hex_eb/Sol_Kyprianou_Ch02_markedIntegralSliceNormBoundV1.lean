-- Prove2me | solution 1 for Kyprianou.Ch02.markedIntegralSliceNormBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:14:12.202994+00:00
-- url     : https://prove2.me/submissions/b9dd2c08-ef6d-4e53-a5e8-ddf79cde9e77

import Mathlib
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (μ : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hsmall : ∀ x ∈ A, |x| < 1)
    (T t : ℝ≥0) (ht : 0 < t) (htT : t ≤ T) (c : ℝ) (hc : 0 ≤ c)
    (hcut : μ (Set.Ioc (0 : ℝ) (T : ℝ) ×ˢ
      {x : ℝ | c < |x| ∧ |x| < 1}) = 0)
    (hslice : μ ({(t : ℝ)} ×ˢ A) ≤ 1) :
    |∫ z in {(t : ℝ)} ×ˢ A, z.2 ∂μ| ≤ c := by
  set S := ({(t : ℝ)} ×ˢ A) with hS
  haveI : IsFiniteMeasure (μ.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt hslice ENNReal.one_lt_top⟩
  have hae : ∀ᵐ z ∂(μ.restrict S), ‖z.2‖ ≤ c := by
    rw [ae_iff, Measure.restrict_apply' ((measurableSet_singleton _).prod hA)]
    apply measure_mono_null _ hcut
    intro z ⟨hz1, hz2⟩
    simp only [Set.mem_setOf_eq, not_le, Real.norm_eq_abs] at hz1
    simp only [hS, Set.mem_prod, Set.mem_singleton_iff, Set.mem_setOf_eq, Set.mem_Ioc] at hz2 ⊢
    refine ⟨⟨?_, ?_⟩, hz1, hsmall _ hz2.2⟩
    · rw [hz2.1]; exact_mod_cast ht
    · rw [hz2.1]; exact_mod_cast htT
  have := norm_integral_le_of_norm_le_const hae
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  have hm : (μ.restrict S).real Set.univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hslice)
  nlinarith [measureReal_nonneg (μ := μ.restrict S) (s := Set.univ)]
