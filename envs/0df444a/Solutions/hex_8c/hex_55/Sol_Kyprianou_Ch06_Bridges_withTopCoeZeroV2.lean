-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:46:27.917783+00:00
-- url     : https://prove2.me/submissions/905ec54e-80bf-4834-bdad-d5bb16e48d5a

import Mathlib
set_option autoImplicit false

theorem solution : ((0 : NNReal) : WithTop NNReal) = 0 := by
  simp
