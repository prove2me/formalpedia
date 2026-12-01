-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:07:57.060075+00:00
-- url     : https://prove2.me/submissions/4dd1ca3f-e616-4136-9a0f-6e30adcee85d

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a : NNReal) : a - a = 0 := by
  simp
