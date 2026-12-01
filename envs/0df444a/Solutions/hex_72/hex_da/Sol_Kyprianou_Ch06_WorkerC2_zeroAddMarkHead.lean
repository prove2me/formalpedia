-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.zeroAddMarkHead
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:59:38.578603+00:00
-- url     : https://prove2.me/submissions/83d60af0-5255-460d-a87b-9f18d915ecb5

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : 0 + a = a :=
  zero_add a
