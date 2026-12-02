-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.measureZeroRestrictV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:10:54.59322+00:00
-- url     : https://prove2.me/submissions/f1d151c7-b1ba-41c7-96fe-dad7b8a6ba7d

import Mathlib
set_option autoImplicit false
open MeasureTheory
theorem solution (α : Type) [MeasurableSpace α] (s : Set α) :
    (0 : Measure α).restrict s = 0 := by
  simp
