-- Prove2me | solution 4 for Kyprianou.Ch08.ae_null_of_pointwise_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T13:13:40.505787+00:00
-- url     : https://prove2.me/submissions/d9d75cb7-5e33-457a-b1cb-0897ae57f943

import Mathlib

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {α : Type} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    (h : ∀ᵐ a ∂μ, p a) : μ { a | ¬ p a } = 0 := by
  exact (MeasureTheory.ae_iff).mp h