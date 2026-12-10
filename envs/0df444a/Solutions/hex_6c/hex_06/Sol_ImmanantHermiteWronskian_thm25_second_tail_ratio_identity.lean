-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm25_second_tail_ratio_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:38:32.825191+00:00
-- url     : https://prove2.me/submissions/436544b3-bad4-4e0b-a276-8098d35a3b67

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (a0 b0 : Int) :
    -(a0 * (a0 - 1)) - b0 * (b0 - 1) + 2 * (a0 * b0) =
      -((a0 - b0) * (a0 - b0)) + (a0 + b0) := by
  have h1 : (a0 - b0) * (a0 - b0) = a0 * a0 - 2 * (a0 * b0) + b0 * b0 := by
    calc (a0 - b0) * (a0 - b0)
        = a0 * a0 - a0 * b0 - b0 * a0 + b0 * b0 := by
            simp [Int.sub_mul, Int.mul_sub]
            omega
      _ = a0 * a0 - 2 * (a0 * b0) + b0 * b0 := by
            rw [Int.mul_comm b0 a0]
            omega
  have ha : a0 * (a0 - 1) = a0 * a0 - a0 := by simp [Int.mul_sub, Int.mul_one]
  have hb : b0 * (b0 - 1) = b0 * b0 - b0 := by simp [Int.mul_sub, Int.mul_one]
  rw [h1, ha, hb]
  omega
