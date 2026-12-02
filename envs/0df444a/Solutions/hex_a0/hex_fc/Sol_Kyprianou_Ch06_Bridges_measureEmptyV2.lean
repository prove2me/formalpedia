-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:07:09.279617+00:00
-- url     : https://prove2.me/submissions/eb7898de-a102-4d07-9747-a56a62f5190b

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : μ ∅ = 0 := by
  simp
