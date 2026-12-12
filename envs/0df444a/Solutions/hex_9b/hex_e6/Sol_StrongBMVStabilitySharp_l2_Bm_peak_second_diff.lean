-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_Bm_peak_second_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:48:18.470308+00:00
-- url     : https://prove2.me/submissions/b19d99f5-21e1-4eb9-a3bc-deeead38138f

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m : Int) :
    2 * bNum m (m - 4) - 2 * bNum m (m - 3)
      = 20 * (m - 1) * m * (2 * m - 1) - 30 * (m * m) * ((m - 1) * (m - 1)) := by
  unfold bNum
  have e1 : m - 4 + 1 = m - 3 := by omega
  have e2 : m - 4 + 2 = m - 2 := by omega
  have e3 : m - 4 + 3 = m - 1 := by omega
  have e4 : m - 4 + 4 = m := by omega
  have e5 : 5 * m - 5 - (m - 4) = 4 * m - 1 := by omega
  have e6 : m - 3 + 1 = m - 2 := by omega
  have e7 : m - 3 + 2 = m - 1 := by omega
  have e8 : m - 3 + 3 = m := by omega
  have e9 : m - 3 + 4 = m + 1 := by omega
  have e10 : 5 * m - 5 - (m - 3) = 4 * m - 2 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  have facL :
      2 * ((m - 3) * (m - 2) * (m - 1) * m * (4 * m - 1))
      - 2 * ((m - 2) * (m - 1) * m * (m + 1) * (4 * m - 2))
      = ((m - 1) * m) * (2 * ((m - 2) * ((m - 3) * (4 * m - 1) - (m + 1) * (4 * m - 2)))) := by
    have t1 : 2 * ((m - 3) * (m - 2) * (m - 1) * m * (4 * m - 1))
            = ((m - 1) * m) * (2 * ((m - 2) * ((m - 3) * (4 * m - 1)))) := by
      calc 2 * ((m - 3) * (m - 2) * (m - 1) * m * (4 * m - 1))
          = 2 * ((m - 3) * ((m - 2) * (((m - 1) * m) * (4 * m - 1)))) := by simp only [Int.mul_assoc]
      _ = 2 * ((m - 3) * (((m - 1) * m) * ((m - 2) * (4 * m - 1)))) := by
            rw [Int.mul_left_comm (m - 2) ((m - 1) * m)]
      _ = 2 * (((m - 1) * m) * ((m - 3) * ((m - 2) * (4 * m - 1)))) := by
            rw [Int.mul_left_comm (m - 3) ((m - 1) * m)]
      _ = ((m - 1) * m) * (2 * ((m - 2) * ((m - 3) * (4 * m - 1)))) := by
            rw [Int.mul_left_comm 2 ((m - 1) * m), Int.mul_left_comm (m - 3) (m - 2)]
    have t2 : 2 * ((m - 2) * (m - 1) * m * (m + 1) * (4 * m - 2))
            = ((m - 1) * m) * (2 * ((m - 2) * ((m + 1) * (4 * m - 2)))) := by
      calc 2 * ((m - 2) * (m - 1) * m * (m + 1) * (4 * m - 2))
          = 2 * ((m - 2) * (((m - 1) * m) * ((m + 1) * (4 * m - 2)))) := by simp only [Int.mul_assoc]
      _ = 2 * (((m - 1) * m) * ((m - 2) * ((m + 1) * (4 * m - 2)))) := by
            rw [Int.mul_left_comm (m - 2) ((m - 1) * m)]
      _ = ((m - 1) * m) * (2 * ((m - 2) * ((m + 1) * (4 * m - 2)))) := Int.mul_left_comm 2 ((m - 1) * m) _
    rw [t1, t2, ← Int.mul_sub, ← Int.mul_sub, ← Int.mul_sub]
  have facR :
      20 * (m - 1) * m * (2 * m - 1) - 30 * (m * m) * ((m - 1) * (m - 1))
      = ((m - 1) * m) * (20 * (2 * m - 1) - 30 * ((m - 1) * m)) := by
    have t1 : 20 * (m - 1) * m * (2 * m - 1) = ((m - 1) * m) * (20 * (2 * m - 1)) := by
      calc 20 * (m - 1) * m * (2 * m - 1)
          = 20 * (((m - 1) * m) * (2 * m - 1)) := by simp only [Int.mul_assoc]
      _ = ((m - 1) * m) * (20 * (2 * m - 1)) := Int.mul_left_comm 20 ((m - 1) * m) _
    have t2 : 30 * (m * m) * ((m - 1) * (m - 1)) = ((m - 1) * m) * (30 * ((m - 1) * m)) := by
      have sq : (m * m) * ((m - 1) * (m - 1)) = ((m - 1) * m) * ((m - 1) * m) := by
        calc (m * m) * ((m - 1) * (m - 1))
            = m * (m * ((m - 1) * (m - 1))) := Int.mul_assoc _ _ _
        _ = m * ((m - 1) * (m * (m - 1))) := by rw [Int.mul_left_comm m (m - 1)]
        _ = ((m - 1) * m) * ((m - 1) * m) := by
              rw [← Int.mul_assoc m (m - 1), Int.mul_comm m (m - 1)]
      rw [Int.mul_assoc, sq, Int.mul_left_comm 30 ((m - 1) * m)]
    rw [t1, t2, ← Int.mul_sub]
  rw [facL, facR]
  congr 1
  have i1 : (m - 3) * (4 * m - 1) = 4 * (m * m) - 13 * m + 3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a : m * (4 * m) = 4 * (m * m) := Int.mul_left_comm m 4 m
    omega
  have i2 : (m + 1) * (4 * m - 2) = 4 * (m * m) + 2 * m - 2 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
    have a : m * (4 * m) = 4 * (m * m) := Int.mul_left_comm m 4 m
    omega
  have i3 : (m - 1) * m = m * m - m := by rw [Int.sub_mul, Int.one_mul]
  rw [i1, i2, i3]
  have i4 : (m - 2) * (4 * (m * m) - 13 * m + 3 - (4 * (m * m) + 2 * m - 2))
          = -(15 * (m * m)) + 35 * m - 10 := by
    have hdiff : 4 * (m * m) - 13 * m + 3 - (4 * (m * m) + 2 * m - 2) = -(15 * m) + 5 := by omega
    rw [hdiff, Int.sub_mul, Int.mul_add, Int.mul_neg]
    have a : m * (15 * m) = 15 * (m * m) := Int.mul_left_comm m 15 m
    omega
  rw [i4]; omega
