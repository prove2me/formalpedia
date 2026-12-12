-- Prove2me | solution 2 for StrongBMVStabilitySharp.l2_palindromic_peak_second_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:49:19.792813+00:00
-- url     : https://prove2.me/submissions/b4b055bb-55be-4821-8d1a-47c5adcbbd4d

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m : Int) :
    2 * dNum m (m - 4) - 2 * dNum m (m - 3)
      = -10 * m * (m - 2) * (m - 1) * (3 * m + 7) := by
  unfold dNum
  have e1 : m - 4 + 1 = m - 3 := by omega
  have e2 : m - 4 + 2 = m - 2 := by omega
  have e3 : m - 4 + 3 = m - 1 := by omega
  have e4 : m - 3 + 1 = m - 2 := by omega
  have e5 : m - 3 + 2 = m - 1 := by omega
  have e6 : m - 3 + 3 = m := by omega
  rw [e1, e2, e3, e4, e5, e6]
  have q1 : (m - 4) * (m - 4) - 5 * (m - 4) * m + 9 * (m - 4) + 10 * (m * m) - 10 * m + 20
      = 6 * (m * m) + 11 * m := by
    have s : (m - 4) * (m - 4) = m * m - 8 * m + 16 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have t : 5 * (m - 4) * m = 5 * (m * m) - 20 * m := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc]; omega
    rw [s, t]; omega
  have q2 : (m - 3) * (m - 3) - 5 * (m - 3) * m + 9 * (m - 3) + 10 * (m * m) - 10 * m + 20
      = 6 * (m * m) + 8 * m + 2 := by
    have s : (m - 3) * (m - 3) = m * m - 6 * m + 9 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have t : 5 * (m - 3) * m = 5 * (m * m) - 15 * m := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc]; omega
    rw [s, t]; omega
  rw [q1, q2]
  have f1 : 6 * (m * m) + 11 * m = m * (6 * m + 11) := by
    rw [Int.mul_add, Int.mul_left_comm m 6 m, Int.mul_comm m 11]
  rw [f1]
  have facL : 2 * ((m - 3) * (m - 2) * (m - 1) * (m * (6 * m + 11)))
      - 2 * ((m - 2) * (m - 1) * m * (6 * (m * m) + 8 * m + 2))
      = ((m - 2) * (m - 1) * m) * (2 * ((m - 3) * (6 * m + 11)) - 2 * (6 * (m * m) + 8 * m + 2)) := by
    have t1 : 2 * ((m - 3) * (m - 2) * (m - 1) * (m * (6 * m + 11)))
        = (m - 2) * (m - 1) * m * (2 * ((m - 3) * (6 * m + 11))) := by
      calc 2 * ((m - 3) * (m - 2) * (m - 1) * (m * (6 * m + 11)))
          = 2 * ((m - 3) * (((m - 2) * (m - 1) * m) * (6 * m + 11))) := by simp only [Int.mul_assoc]
      _ = 2 * (((m - 2) * (m - 1) * m) * ((m - 3) * (6 * m + 11))) := by
            rw [Int.mul_left_comm (m - 3) ((m - 2) * (m - 1) * m) (6 * m + 11)]
      _ = ((m - 2) * (m - 1) * m) * (2 * ((m - 3) * (6 * m + 11))) :=
            Int.mul_left_comm 2 ((m - 2) * (m - 1) * m) _
    have t2 : 2 * ((m - 2) * (m - 1) * m * (6 * (m * m) + 8 * m + 2))
        = (m - 2) * (m - 1) * m * (2 * (6 * (m * m) + 8 * m + 2)) :=
      Int.mul_left_comm 2 ((m - 2) * (m - 1) * m) _
    rw [t1, t2, ← Int.mul_sub]
  rw [facL]
  have inner : 2 * ((m - 3) * (6 * m + 11)) - 2 * (6 * (m * m) + 8 * m + 2) = -(10 * (3 * m + 7)) := by
    have e : (m - 3) * (6 * m + 11) = 6 * (m * m) - 7 * m - 33 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have a : m * (6 * m) = 6 * (m * m) := Int.mul_left_comm m 6 m
      have b : m * 11 = 11 * m := Int.mul_comm m 11
      omega
    rw [e]; omega
  rw [inner]
  calc (m - 2) * (m - 1) * m * -(10 * (3 * m + 7))
      = -(10 * ((m - 2) * (m - 1) * m * (3 * m + 7))) := by
        rw [Int.mul_neg, Int.mul_left_comm ((m - 2) * (m - 1) * m) 10 (3 * m + 7)]
  _ = -10 * m * (m - 2) * (m - 1) * (3 * m + 7) := by
        have h : (m - 2) * (m - 1) * m = m * (m - 2) * (m - 1) := by
          rw [Int.mul_comm ((m - 2) * (m - 1)) m, ← Int.mul_assoc]
        rw [h, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul]
        simp only [Int.mul_assoc]
