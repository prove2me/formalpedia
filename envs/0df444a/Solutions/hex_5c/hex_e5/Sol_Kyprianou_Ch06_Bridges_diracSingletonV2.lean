-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.diracSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:37:17.33985+00:00
-- url     : https://prove2.me/submissions/946765fd-6f57-4a02-82e5-e85558d1b80c

import Mathlib.MeasureTheory.Measure.Dirac
open MeasureTheory
set_option autoImplicit false
theorem solution (α : Type) [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    Measure.dirac a {a} = 1 := by
  simp
