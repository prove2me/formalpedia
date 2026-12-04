-- Prove2me | solution 3 for TaoFivePrimes.mawia_reciprocal_sum_upper_bound_large
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T08:21:09.557576+00:00
-- url     : https://prove2.me/submissions/30f4050f-1e09-499f-a14e-e6cbad311f10

import Mathlib
import Theorems.hex_c2.hex_25.Thm_TaoFivePrimes_mawia_reciprocal_sum_bound_large

set_option autoImplicit false

theorem solution (x : ℝ) (hlarge : 10 ^ 8 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) ≤
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        4 / (Real.log x) ^ 3 := by
  have h := TaoFivePrimes.mawia_reciprocal_sum_bound_large x hlarge
  linarith [(abs_le.mp h).2]
