-- Prove2me | solution 8 for Kyprianou.Ch08.ae_null_of_pointwise_agreement
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T13:30:42.855212+00:00
-- url     : https://prove2.me/submissions/62b3308b-f871-4564-aafd-a42e9ff25600

import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory Set Filter

theorem solution : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    (h : ∀ᵐ a ∂μ, p a), μ { a | ¬ p a } = 0 := by
  intro α _ μ p h
  exact MeasureTheory.ae_iff.mpr h
