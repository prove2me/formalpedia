-- Prove2me | solution 1 for YM245Core.mercator_stirling_and_4d_linf_shell
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:59:45.384149+00:00
-- url     : https://prove2.me/submissions/28c0d67d-637a-4373-a61e-794fa49290a6

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem solution (m : Int) :
    1 + 3 + 2 = 6 ∧
    1 + 7 + 12 + 6 = 26 ∧
    (2 * m + 1) ^ 4 - (2 * m - 1) ^ 4 = 64 * m ^ 3 + 16 * m := by
  refine ⟨rfl, rfl, ?_⟩
  have hm2 : m * (2 * m) = 2 * (m * m) := by
    rw [← Int.mul_assoc, Int.mul_comm m 2, Int.mul_assoc]
  have hsq1 : (2 * m + 1) * (2 * m + 1) = (4 * (m * m) + 1) + 4 * m := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_assoc, hm2]
    omega
  have hsq2 : (2 * m - 1) * (2 * m - 1) = (4 * (m * m) + 1) - 4 * m := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc, hm2]
    omega
  have hp4 : ∀ a : Int, a ^ 4 = (a * a) * (a * a) := fun a => by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
  have hp3 : m ^ 3 = m * (m * m) := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
  have hid : ∀ u v : Int, (u + v) * (u + v) - (u - v) * (u - v) = 4 * (u * v) := fun u v => by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have hcomm : v * u = u * v := Int.mul_comm v u
    omega
  rw [hp4 (2 * m + 1), hp4 (2 * m - 1), hsq1, hsq2, hp3, hid (4 * (m * m) + 1) (4 * m)]
  have hm4 : (m * m) * (4 * m) = 4 * (m * (m * m)) := by
    rw [Int.mul_comm (m * m) (4 * m), Int.mul_assoc]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, hm4]
  omega
