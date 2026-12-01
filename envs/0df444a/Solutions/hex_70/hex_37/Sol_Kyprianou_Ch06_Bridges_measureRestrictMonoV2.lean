-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureRestrictMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:37:22.367683+00:00
-- url     : https://prove2.me/submissions/41256b36-9e44-4f7e-ae56-d7bfc4ad35f1

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem solution (α : Type) [MeasurableSpace α] (μ : Measure α) (S T : Set α) (h : S ⊆ T) : μ.restrict S ≤ μ.restrict T := by
  exact Measure.restrict_mono h le_rfl
