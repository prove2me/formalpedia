-- Prove2me | solution 1 for DistanceLaplacianCritical.hamming_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:08:46.234515+00:00
-- url     : https://prove2.me/submissions/6cf04282-1f65-40dd-b7e3-e03c30bc9dcb

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (d q : Nat) (hd : 3 ≤ d) (hq : 2 ≤ q)
    (hbound : 2 * d * (q - 1) + 2 ≤ q ^ d) :
    (d * (q - 2) + 2) + (d - 2) + 1 + (q ^ d - 2 * d * (q - 1) - 2) + d + d * (q - 2) + 1 = q ^ d := by
  have hq2 : q - 1 = (q - 2) + 1 := by omega
  have hmul : 2 * d * (q - 1) = 2 * (d * (q - 2)) + 2 * d := by
    rw [hq2, Nat.mul_add, Nat.mul_one, Nat.two_mul, Nat.add_mul]
    omega
  omega
