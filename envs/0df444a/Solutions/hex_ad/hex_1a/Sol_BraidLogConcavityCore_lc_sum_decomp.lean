-- Prove2me | solution 1 for BraidLogConcavityCore.lc_sum_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:03:46.764235+00:00
-- url     : https://prove2.me/submissions/35df5505-cd29-4486-b087-427da85bafec

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (am a ap bm b bp : Int) :
    (a + b) ^ 2 - (am + bm) * (ap + bp) =
      (a ^ 2 - am * ap) + (b ^ 2 - bm * bp) + (2 * a * b - am * bp - ap * bm) := by
  have h1 : (a + b) ^ 2 = (a + b) * (a + b) := by simp [Int.pow_succ]
  have h2 : a ^ 2 = a * a := by simp [Int.pow_succ]
  have h3 : b ^ 2 = b * b := by simp [Int.pow_succ]
  rw [h1, h2, h3]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
  have hcomm1 : b * a = a * b := Int.mul_comm b a
  have hcomm2 : bm * ap = ap * bm := Int.mul_comm bm ap
  have hassoc : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
  omega
