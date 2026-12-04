-- Prove2me | solution 3 for TaoFivePrimes.mawia_reciprocal_sum_lower_bound_large
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T08:21:13.454016+00:00
-- url     : https://prove2.me/submissions/0675b97f-02bc-42c3-92db-f6386b02dbef

import Mathlib
import Theorems.hex_c2.hex_25.Thm_TaoFivePrimes_mawia_reciprocal_sum_bound_large

set_option autoImplicit false

theorem solution (x : ℝ) (hlarge : 10 ^ 8 ≤ x) :
    Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) -
        4 / (Real.log x) ^ 3 ≤
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ) := by
  have h := TaoFivePrimes.mawia_reciprocal_sum_bound_large x hlarge
  linarith [(abs_le.mp h).1]
