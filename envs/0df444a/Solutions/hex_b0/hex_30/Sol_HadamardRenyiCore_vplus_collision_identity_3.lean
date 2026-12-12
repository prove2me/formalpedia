-- Prove2me | solution 3 for HadamardRenyiCore.vplus_collision_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:03:42.149765+00:00
-- url     : https://prove2.me/submissions/274d2d13-2477-47d2-b547-0c8a0fd04818

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0
import Theorems.hex_6a.hex_61.Thm_HadamardRenyiCore_expand_sq_add

open HadamardRenyiCore

theorem solution (s : Int) :
    (s + 1) * (s + 1) * (s + 1) + (s - 1) = s * (s * s + 3 * s + 4) := by
  rw [expand_sq_add s 1]
  have hL : (s * s + 2 * (s * 1) + 1 * 1) * (s + 1) = s * (s * s) + 3 * (s * s) + 3 * s + 1 := by
    simp only [Int.mul_one]
    rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul, Int.one_mul]
    have a1 : s * s * s = s * (s * s) := Int.mul_assoc s s s
    have a2 : 2 * s * s = 2 * (s * s) := Int.mul_assoc 2 s s
    rw [a1, a2]; omega
  have hR : s * (s * s + 3 * s + 4) = s * (s * s) + 3 * (s * s) + 4 * s := by
    rw [Int.mul_add, Int.mul_add]
    have a3 : s * (3 * s) = 3 * (s * s) := by
      rw [Int.mul_comm s (3 * s), Int.mul_assoc 3 s s]
    have a4 : s * 4 = 4 * s := Int.mul_comm s 4
    rw [a3, a4]
  rw [hL, hR]
  omega
