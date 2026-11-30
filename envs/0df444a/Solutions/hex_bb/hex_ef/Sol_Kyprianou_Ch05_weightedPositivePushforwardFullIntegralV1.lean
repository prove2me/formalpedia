-- Prove2me | solution 1 for Kyprianou.Ch05.weightedPositivePushforwardFullIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:58:35.816686+00:00
-- url     : https://prove2.me/submissions/824c92a0-2b0b-475b-a6c4-aae18d7e5346

import Theorems.hex_8e.hex_cf.Thm_Kyprianou_Ch05_weightedPositivePushforwardIntegralV1
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (Pi : Measure E)
    (q : E → ℝ) (hq : Measurable q) (hpos : ∀ᵐ z ∂Pi, 0 ≤ q z)
    (f : ℝ → ℂ) (hf : Measurable f) (hzero : f 0 = 0) :
    (∫ y in Ioi (0 : ℝ), f y ∂(Pi.map q)) = ∫ z, f (q z) ∂Pi := by
  rw [Kyprianou.Ch05.weightedPositivePushforwardIntegralV1 Pi q hq f hf,
    ← integral_indicator (measurableSet_lt measurable_const hq)]
  apply integral_congr_ae
  filter_upwards [hpos] with z hz
  by_cases h : 0 < q z
  · exact indicator_of_mem h _
  · have hn : z ∉ {a : E | 0 < q a} := h
    rw [indicator_of_notMem hn,le_antisymm (le_of_not_gt h) hz,hzero]
