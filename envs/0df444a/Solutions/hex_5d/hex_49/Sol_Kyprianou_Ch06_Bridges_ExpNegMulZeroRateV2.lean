-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ExpNegMulZeroRateV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:51:59.719753+00:00
-- url     : https://prove2.me/submissions/ffcf6912-2376-4bae-88a5-03067e9ea841

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem solution (s : Real) : Real.exp (-(0 * s)) = 1 := by
  simp
