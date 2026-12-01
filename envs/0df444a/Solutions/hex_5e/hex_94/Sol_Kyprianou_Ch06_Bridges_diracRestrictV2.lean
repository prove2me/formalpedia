-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diracRestrictV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:23:30.378362+00:00
-- url     : https://prove2.me/submissions/81afb537-1037-479f-80a2-b8a87f51c55b

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (a : α) : (Measure.dirac a) Set.univ = 1 := by
  simp
