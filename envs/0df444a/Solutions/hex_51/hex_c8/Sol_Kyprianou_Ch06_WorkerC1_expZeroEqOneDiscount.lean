-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.expZeroEqOneDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:54:48.011664+00:00
-- url     : https://prove2.me/submissions/64fa0b5c-81e4-4e0a-8718-0add2c5215a3

import Mathlib
set_option autoImplicit false
theorem solution : Real.exp 0 = 1 :=
  Real.exp_zero
