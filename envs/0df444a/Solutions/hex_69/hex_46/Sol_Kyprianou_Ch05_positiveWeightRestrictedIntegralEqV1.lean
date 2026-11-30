-- Prove2me | solution 1 for Kyprianou.Ch05.positiveWeightRestrictedIntegralEqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:29:13.025085+00:00
-- url     : https://prove2.me/submissions/83a68f8c-796b-4b22-9e5c-0394b0a1619b

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (μ : Measure E)
    (R : Set E) (hR : MeasurableSet R) (q : E → ℝ) (hq : Measurable q) :
    (∫⁻ z in R ∩ {y | 0 < q y}, ENNReal.ofReal (q z) ∂μ) =
      ∫⁻ z in R, ENNReal.ofReal (q z) ∂μ := by
  have hS : MeasurableSet {y : E | 0 < q y} := measurableSet_lt measurable_const hq
  rw [Set.inter_comm R, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
  apply lintegral_congr
  intro z
  by_cases hz : 0 < q z
  · exact indicator_of_mem hz _
  · have hn : z ∉ {y : E | 0 < q y} := hz
    rw [indicator_of_notMem hn, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz)]
