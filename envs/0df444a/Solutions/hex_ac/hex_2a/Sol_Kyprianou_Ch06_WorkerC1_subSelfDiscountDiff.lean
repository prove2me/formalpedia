-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.subSelfDiscountDiff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:08:39.65858+00:00
-- url     : https://prove2.me/submissions/564ed1d3-630e-4d45-8fb5-74bc3f869334

import Mathlib
set_option autoImplicit false
theorem solution (a : Real) : a - a = 0 :=
  sub_self a
