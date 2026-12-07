-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.measureZeroRestrictV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:12.683403+00:00
-- url     : https://prove2.me/submissions/d3e2c7cb-1769-4c53-8cbb-7ece759caa62

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution
    (α : Type) [MeasurableSpace α] (s : Set α) :
    (0 : Measure α).restrict s = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
