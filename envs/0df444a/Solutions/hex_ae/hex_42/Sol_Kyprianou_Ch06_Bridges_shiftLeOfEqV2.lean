-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeOfEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:23:24.029318+00:00
-- url     : https://prove2.me/submissions/ff682ce6-37ca-46c5-8f9d-80966e033373

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : a = b) : a ≤ b := by
  exact le_of_eq h
