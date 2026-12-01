-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.mulZeroMarkTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:21:59.398152+00:00
-- url     : https://prove2.me/submissions/190eea37-7bce-4406-83a4-67adf93711ce

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a * 0 = 0 :=
  mul_zero a
