-- Prove2me | solution 1 for LiPrimeGaps168.gap_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:07:35.235426+00:00
-- url     : https://prove2.me/submissions/6a98321a-df29-4773-b7b4-127ee016900d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_49.hex_46.Thm_LiPrimeGaps168_two_hits
import Theorems.hex_1d.hex_d9.Thm_primeGaps168_gap_of_two_hits
open Filter
theorem solution :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) -
      (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 := by
  exact primeGaps168_gap_of_two_hits LiPrimeGaps168.two_hits
