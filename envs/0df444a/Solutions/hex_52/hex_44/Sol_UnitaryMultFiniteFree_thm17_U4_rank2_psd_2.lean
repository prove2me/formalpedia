-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm17_U4_rank2_psd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:18:00.928997+00:00
-- url     : https://prove2.me/submissions/9b13d4ec-d7c2-4f8b-8eb5-f99e84e4e520

import Theorems.hex_06.hex_1b.Thm_UnitaryMultFiniteFree_int_mul_nonneg
import Theorems.hex_fb.hex_d9.Thm_UnitaryMultFiniteFree_int_sq_nonneg
import Theorems.hex_41.hex_3e.Thm_UnitaryMultFiniteFree_mul_four_rearrange

open UnitaryMultFiniteFree

theorem solution (x y z : Int) :
    0 ≤ 6 * (x * x) + y * y + 6 * (z * z) - 4 * (x * y) - 4 * (y * z) + 4 * (x * z) := by
  have h1 : (2 * x - y + 2 * z) * (2 * x - y + 2 * z) =
      4 * (x * x) + y * y + 4 * (z * z) - 4 * (x * y) - 4 * (y * z) + 8 * (x * z) := by
    have a1 : (2 * x - y + 2 * z) * (2 * x) = 4 * (x * x) - 2 * (x * y) + 4 * (x * z) := by
      rw [Int.add_mul, Int.sub_mul]
      have p1 : (2 * x) * (2 * x) = 4 * (x * x) := mul_four_rearrange 2 x 2 x
      have p2 : y * (2 * x) = 2 * (x * y) := by rw [Int.mul_comm y (2 * x), Int.mul_assoc]
      have p3 : (2 * z) * (2 * x) = 4 * (x * z) := by
        rw [mul_four_rearrange 2 z 2 x, Int.mul_comm z x]
        rfl
      rw [p1, p2, p3]
    have a2 : (2 * x - y + 2 * z) * y = 2 * (x * y) - y * y + 2 * (y * z) := by
      rw [Int.add_mul, Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm z y]
    have a3 : (2 * x - y + 2 * z) * (2 * z) = 4 * (x * z) - 2 * (y * z) + 4 * (z * z) := by
      rw [Int.add_mul, Int.sub_mul]
      have q1 : (2 * x) * (2 * z) = 4 * (x * z) := mul_four_rearrange 2 x 2 z
      have q2 : y * (2 * z) = 2 * (y * z) := by
        rw [Int.mul_comm y (2 * z), Int.mul_assoc, Int.mul_comm z y]
      have q3 : (2 * z) * (2 * z) = 4 * (z * z) := mul_four_rearrange 2 z 2 z
      rw [q1, q2, q3]
    rw [Int.mul_add, Int.mul_sub, a1, a2, a3]
    omega
  have h2 : (x - z) * (x - z) = x * x - 2 * (x * z) + z * z := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm z x]
    omega
  have hsum : 6 * (x * x) + y * y + 6 * (z * z) - 4 * (x * y) - 4 * (y * z) + 4 * (x * z)
      = (2 * x - y + 2 * z) * (2 * x - y + 2 * z) + 2 * ((x - z) * (x - z)) := by
    rw [h1, h2]
    omega
  rw [hsum]
  exact Int.add_nonneg (int_sq_nonneg _) (int_mul_nonneg (by omega) (int_sq_nonneg _))
