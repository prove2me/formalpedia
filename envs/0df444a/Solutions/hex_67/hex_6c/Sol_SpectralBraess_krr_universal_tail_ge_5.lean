-- Prove2me | solution 1 for SpectralBraess.krr_universal_tail_ge_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:06:51.754836+00:00
-- url     : https://prove2.me/submissions/e38fb0c1-2790-4d14-94dc-e79494b9f2e0

import Theorems.hex_a3.hex_17.Thm_SpectralBraess_int_sq_nonneg

open SpectralBraess

theorem solution (r : Int) (hr : 5 ≤ r) :
    793881 * (r * (r + 1)) - 891000 * (3 * (r * r) + 2 * r) + 1000000 * (2 * (r * r) + 2) > 0 := by
  have hid : 793881 * (r * (r + 1)) - 891000 * (3 * (r * r) + 2 * r) + 1000000 * (2 * (r * r) + 2) =
             120881 * (r * r) - 988119 * r + 2000000 := by
    rw [Int.mul_add r r 1, Int.mul_one]; omega
  rw [hid]
  -- Write r = 5 + k with k >= 0!
  let k := r - 5
  have hk : 0 ≤ k := by omega
  have hrk : r = 5 + k := by omega
  rw [hrk]
  have hsq : (5 + k) * (5 + k) = 25 + 10 * k + k * k := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [hsq]
  have hknn : 0 ≤ k * k := int_sq_nonneg k
  -- 120881*(25 + 10k + k^2) - 988119*(5 + k) + 2000000 = 81430 + 220691*k + 120881*k^2 > 0!
  omega
