-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.powZeroDiscountBase
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:08:49.03522+00:00
-- url     : https://prove2.me/submissions/63cf8bf0-cd27-4507-89b7-26d3b5db6dd4

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a ^ 0 = 1 :=
  pow_zero a
