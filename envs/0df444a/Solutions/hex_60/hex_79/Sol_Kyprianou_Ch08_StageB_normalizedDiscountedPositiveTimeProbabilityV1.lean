-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.normalizedDiscountedPositiveTimeProbabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:32:36.785344+00:00
-- url     : https://prove2.me/submissions/ae2b6b83-0676-41b3-9af4-bf4205aa18b0

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_7e.hex_3d.Thm_Kyprianou_Ch08_StageB_discountedAt_eq_posTimeThresholdLIntegralV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (q : ℝ) (hq : 0 < q) :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧
      ∀ g : ℝ≥0 → ℝ≥0∞, Measurable g →
        (∫⁻ t, g t ∂ν) = ENNReal.ofReal q *
          (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
            g t ∂positiveTimeLebesgue) := by
  let w (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  have hw : Measurable w :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_coe_nnreal_real)).ennreal_ofReal
  let ν := positiveTimeLebesgue.withDensity (fun t => ENNReal.ofReal q * w t)
  have hν (g : ℝ≥0 → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ t, g t ∂ν) = ENNReal.ofReal q * ∫⁻ t, w t * g t ∂positiveTimeLebesgue := by
    change (∫⁻ t, g t ∂(positiveTimeLebesgue.withDensity (fun t => ENNReal.ofReal q * w t))) = _
    have hm : Measurable (fun t => ENNReal.ofReal q * w t) :=
      measurable_const.mul hw
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hg]
    change (∫⁻ t, (ENNReal.ofReal q * w t) * g t ∂positiveTimeLebesgue) = _
    simp only [mul_assoc]
    exact lintegral_const_mul _ (hw.mul hg)
  refine ⟨ν, ⟨?_⟩, hν⟩
  have hW := discountedAt_eq_posTimeThresholdLIntegralV1 q hq ((0 : ℝ≥0) : WithTop ℝ≥0)
  simp only [WithTop.coe_le_coe, zero_le, if_true] at hW
  change ENNReal.ofReal (Real.exp (-q * (0 : ℝ)) / q) =
    ∫⁻ t : ℝ≥0, w t ∂positiveTimeLebesgue at hW
  rw [← lintegral_one, hν (fun _ => 1) measurable_const]
  simp only [mul_one, ← hW, mul_zero, Real.exp_zero, ← ENNReal.ofReal_mul hq.le,
    mul_one_div_cancel hq.ne', ENNReal.ofReal_one]
