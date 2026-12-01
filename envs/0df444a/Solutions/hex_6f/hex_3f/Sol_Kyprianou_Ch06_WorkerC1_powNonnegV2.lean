-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.powNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:54:44.070911+00:00
-- url     : https://prove2.me/submissions/3607e624-104f-4214-b4a6-f79d52d4e374

import Mathlib
set_option autoImplicit false
theorem solution
    (q : Real) (hq : 0 ≤ q) (n : Nat) : 0 ≤ q ^ n := by
  exact pow_nonneg hq n
