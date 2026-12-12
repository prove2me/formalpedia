-- Prove2me | solution 1 for FoldedCubeStarConesSNF.pow2_ge_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:12:56.01024+00:00
-- url     : https://prove2.me/submissions/6706fe44-7896-4709-ab84-d694a08c3383

import Mathlib
theorem solution (d : Nat) (hd : 3 ≤ d) : 8 ≤ 2 ^ d := by
  calc 8 = 2^3 := by norm_num
    _ ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hd
