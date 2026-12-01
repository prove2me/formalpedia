-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:02:40.950157+00:00
-- url     : https://prove2.me/submissions/2d101a97-4a59-4481-bfb3-11d8d4d98b3f

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : a + 0 ≤ a := by
  simp
