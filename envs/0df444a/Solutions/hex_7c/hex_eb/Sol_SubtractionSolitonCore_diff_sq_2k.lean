-- Prove2me | solution 1 for SubtractionSolitonCore.diff_sq_2k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:54:25.892454+00:00
-- url     : https://prove2.me/submissions/42585591-4a4d-4b9e-bed2-5e27208e019e

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (k : Int) : (2 * k + 1) * (2 * k - 1) = 4 * k * k - 1 := by
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
  have ha : (2 * k) * (2 * k) = 4 * k * k := by
    rw [Int.mul_assoc 2 k (2 * k), Int.mul_left_comm k 2 k, ← Int.mul_assoc 2 2 (k * k),
        show (2 : Int) * 2 = 4 from rfl, ← Int.mul_assoc 4 k k]
  rw [ha]; omega
