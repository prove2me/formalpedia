-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.poi_mixture_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:37.896564+00:00
-- url     : https://prove2.me/submissions/4afd017a-7dd6-48e9-97bc-d6915b21b37c

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius



theorem poi_p4 (ι : Type) [Fintype ι] (n : ℝ) (π : Measure (ι → ℝ))
    (hπ : IsProbabilityMeasure π) : IsProbabilityMeasure (poissonMixture n π) := by
  constructor
  unfold poissonMixture
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  have hmeas : ∀ x : ι → ℕ, Measurable (fun p : ι → ℝ =>
      ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {x i}) := by
    intro x
    apply Finset.measurable_prod
    intro i _
    simp only [poissonMeasure_singleton]
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.div_const
    apply Measurable.mul
    · exact Real.measurable_exp.comp (by fun_prop)
    · exact (by fun_prop : Measurable fun p : ι → ℝ => ((Real.toNNReal (n * p i) : ℝ)) ^ (x i))
  rw [← lintegral_tsum (fun x => (hmeas x).aemeasurable)]
  have : ∀ p : ι → ℝ, ∑' x : ι → ℕ, ∏ i, poissonMeasure (Real.toNNReal (n * p i)) {x i} = 1 := by
    intro p
    have h := Measure.tsum_indicator_apply_singleton
      (Measure.pi (fun i => poissonMeasure (Real.toNNReal (n * p i)))) Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, Measure.pi_singleton, measure_univ] at h
    exact h
  simp [this]


end IdentityTesting39.ExactRadius

open IdentityTesting39.ExactRadius

theorem solution (ι : Type) [Fintype ι] (n : ℝ) (π : Measure (ι → ℝ))
    (hπ : IsProbabilityMeasure π) : IsProbabilityMeasure (poissonMixture n π) :=
  poi_p4 ι n π hπ
