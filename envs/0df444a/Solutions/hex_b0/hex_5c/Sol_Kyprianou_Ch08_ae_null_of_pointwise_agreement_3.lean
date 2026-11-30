-- Prove2me | solution 3 for Kyprianou.Ch08.ae_null_of_pointwise_agreement
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T13:08:39.626439+00:00
-- url     : https://prove2.me/submissions/99990014-7bcb-4a98-8b95-c7ece5f18eda

import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory Set Filter

theorem solution : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    (h : ∀ᵐ a ∂μ, p a), μ { a | ¬ p a } = 0 := by
  intro α _ μ p h
  exact MeasureTheory.ae_iff.mpr h
