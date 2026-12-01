-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureRestrictUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:22:46.570674+00:00
-- url     : https://prove2.me/submissions/3d04525b-ab2f-48c7-a7bc-810563afdf53

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure.restrict μ Set.univ = μ := by
  simp
