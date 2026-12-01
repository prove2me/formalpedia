-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.subZeroMarkTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:11:35.787011+00:00
-- url     : https://prove2.me/submissions/a8d4e317-4f87-4bc1-9b6e-4b7601bd14ec

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a - 0 = a :=
  sub_zero a
