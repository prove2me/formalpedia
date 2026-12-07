-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.survivalEventMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:03.787525+00:00
-- url     : https://prove2.me/submissions/ebf02f49-5c98-4973-92d3-ee5a1b82acbb

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal)
    (hLife : Measurable life)
    (s : NNReal) :
    MeasurableSet {w | (s : WithTop NNReal) < life w} := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
