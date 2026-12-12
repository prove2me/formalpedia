-- Prove2me | solution 1 for FiniteFreeRootGaps.dyson_rate_lower_bound_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:15:49.155814+00:00
-- url     : https://prove2.me/submissions/2fec04ef-00a1-4120-9b29-a76e339587cf

import Mathlib
theorem solution (L R : Nat) :
    4 * ((L + 1) * (R + 1)) ≤ (L + R + 2) * (L + R + 2) := by
  nlinarith [sq_nonneg ((L:Int) - R), sq_nonneg (L - R : Int)]
