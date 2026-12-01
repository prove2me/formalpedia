-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.constMeasureMulNonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:30:06.185026+00:00
-- url     : https://prove2.me/submissions/6387c8db-75a9-44e0-81bb-3adeca4f5366

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b :=
  mul_nonneg ha hb
