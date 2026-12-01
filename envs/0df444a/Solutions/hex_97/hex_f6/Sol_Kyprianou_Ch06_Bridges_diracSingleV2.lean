-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diracSingleV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:31:21.161063+00:00
-- url     : https://prove2.me/submissions/98d2a2f7-8d4f-4e9b-b3bc-7706d4689d46

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (a : α) : (Measure.dirac a) {a} = 1 := by
  simp
