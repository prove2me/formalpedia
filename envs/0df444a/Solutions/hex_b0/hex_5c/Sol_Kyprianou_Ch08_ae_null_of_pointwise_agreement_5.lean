-- Prove2me | solution 5 for Kyprianou.Ch08.ae_null_of_pointwise_agreement
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T13:21:13.760736+00:00
-- url     : https://prove2.me/submissions/979807c3-f410-4e57-b00b-899eeb74c102

import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory Set Filter

theorem solution : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    (h : ∀ᵐ a ∂μ, p a), μ { a | ¬ p a } = 0 := by
  intro α _ μ p h
  exact MeasureTheory.ae_iff.mpr h
