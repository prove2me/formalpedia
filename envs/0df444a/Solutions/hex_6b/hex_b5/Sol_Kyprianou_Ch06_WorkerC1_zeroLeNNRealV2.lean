-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.zeroLeNNRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:27:07.603215+00:00
-- url     : https://prove2.me/submissions/ed900faf-bdee-42ab-832a-1a98e65ba2d7

import Mathlib
set_option autoImplicit false
theorem solution
    (a : NNReal) : 0 ≤ a := by
  exact bot_le
