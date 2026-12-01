-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.geomPartialSumMulOneSub
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:22:01.816582+00:00
-- url     : https://prove2.me/submissions/2e60e318-4f13-4a5d-8985-349c61f87099

import Mathlib
set_option autoImplicit false
theorem solution (q : Real) (n : Nat) :
    (∑ i ∈ Finset.range n, q ^ i) * (1 - q) = 1 - q ^ n := by
  have h := geom_sum_mul q n
  linarith [h]
