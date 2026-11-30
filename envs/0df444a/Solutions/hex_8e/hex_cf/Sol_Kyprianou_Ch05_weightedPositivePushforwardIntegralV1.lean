-- Prove2me | solution 1 for Kyprianou.Ch05.weightedPositivePushforwardIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:01:14.563773+00:00
-- url     : https://prove2.me/submissions/73fcd4cb-65e3-47be-b0f8-75798f650bda

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (Pi : Measure E)
    (q : E → ℝ) (hq : Measurable q) (f : ℝ → ℂ) (hf : Measurable f) :
    (∫ y in Ioi (0 : ℝ), f y ∂(Pi.map q)) =
      ∫ z in {y : E | 0 < q y}, f (q z) ∂Pi := by
  rw [← integral_indicator measurableSet_Ioi, integral_map hq.aemeasurable
    (hf.indicator measurableSet_Ioi).aestronglyMeasurable]
  rw [← integral_indicator (measurableSet_lt measurable_const hq)]
  rfl
