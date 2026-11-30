-- Prove2me | solution 1 for Kyprianou.Ch05.weightedPositivePushforwardTruncatedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:01:00.908799+00:00
-- url     : https://prove2.me/submissions/1ce6fe01-2dd1-4e28-854e-18c88c4124ac

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (Pi : Measure E)
    (q : E → ℝ) (hq : Measurable q)
    (hi : Integrable (fun z => min (1 : ℝ) |q z|) Pi) :
    Integrable (fun z : ℝ => min (1 : ℝ) |z|) ((Pi.map q).restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun z : ℝ => min (1 : ℝ) |z|) (Pi.map q) := by fun_prop
  exact ((integrable_map_measure hm hq.aemeasurable).2 hi).integrableOn

