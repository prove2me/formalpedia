-- Prove2me | solution 1 for Kyprianou.Ch02.smallJumpTimeSliceIntegralBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:11:33.315074+00:00
-- url     : https://prove2.me/submissions/ef38cae0-5720-4fb7-908c-b976756ab630

import Mathlib
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (μ : Measure (ℝ × ℝ)) (t e c : ℝ) (hc : 0 ≤ c)
    (hcount : μ ({t} ×ˢ {x : ℝ | e ≤ |x| ∧ |x| < 1}) ≤ 1)
    (hcap : μ ({t} ×ˢ {x : ℝ | c < |x| ∧ |x| < 1}) = 0) :
    |∫ z in ({t} ×ˢ {x : ℝ | e ≤ |x| ∧ |x| < 1}), z.2 ∂μ| ≤ c := by
  set S := ({t} ×ˢ {x : ℝ | e ≤ |x| ∧ |x| < 1}) with hS
  haveI : IsFiniteMeasure (μ.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt hcount ENNReal.one_lt_top⟩
  have hae : ∀ᵐ z ∂(μ.restrict S), ‖z.2‖ ≤ c := by
    rw [ae_iff, Measure.restrict_apply' ?_]
    · apply measure_mono_null _ hcap
      intro z ⟨hz1, hz2⟩
      simp only [Set.mem_setOf_eq, not_le, Real.norm_eq_abs] at hz1
      simp only [hS, Set.mem_prod, Set.mem_singleton_iff, Set.mem_setOf_eq] at hz2 ⊢
      exact ⟨hz2.1, hz1, hz2.2.2⟩
    · exact (measurableSet_singleton t).prod
        ((measurableSet_le measurable_const measurable_abs).inter
          (measurableSet_lt measurable_abs measurable_const))
  have := norm_integral_le_of_norm_le_const hae
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  have hm : (μ.restrict S).real Set.univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hcount)
  nlinarith [measureReal_nonneg (μ := μ.restrict S) (s := Set.univ)]
