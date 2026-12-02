-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ExpNegMulPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:52:30.409929+00:00
-- url     : https://prove2.me/submissions/0e8f21a0-7825-47d7-8282-1ce5d39105a4

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem solution (q t : Real) : 0 < Real.exp (-(q * t)) := by
  exact Real.exp_pos _
