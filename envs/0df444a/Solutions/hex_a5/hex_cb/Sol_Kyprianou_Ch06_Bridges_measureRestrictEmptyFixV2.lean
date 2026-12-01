-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureRestrictEmptyFixV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:11:46.808842+00:00
-- url     : https://prove2.me/submissions/12d0f1f2-e734-45ef-a266-8d9cabd9eaca

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) : Measure.restrict μ ∅ = 0 := by
  simp
