-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_Bm_interior_second_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:48:01.715035+00:00
-- url     : https://prove2.me/submissions/cff8416d-c678-475c-a97f-bc98502a3b49

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m k : Int) :
    bNum m k - 2 * bNum m (k - 1) + bNum m (k - 2)
      = 20 * (k + 1) * (k + 2) * (3 * m - 3 - k) := by
  unfold bNum
  have e1 : k - 1 + 1 = k := by omega
  have e2 : k - 1 + 2 = k + 1 := by omega
  have e3 : k - 1 + 3 = k + 2 := by omega
  have e4 : k - 1 + 4 = k + 3 := by omega
  have e5 : k - 2 + 1 = k - 1 := by omega
  have e6 : k - 2 + 2 = k := by omega
  have e7 : k - 2 + 3 = k + 1 := by omega
  have e8 : k - 2 + 4 = k + 2 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  -- Factor out (k+1)*(k+2)
  have fac :
      (k + 1) * (k + 2) * (k + 3) * (k + 4) * (5 * m - 5 - k)
      - 2 * (k * (k + 1) * (k + 2) * (k + 3) * (5 * m - 5 - (k - 1)))
      + (k - 1) * k * (k + 1) * (k + 2) * (5 * m - 5 - (k - 2))
      = ((k + 1) * (k + 2)) * (
          ((k + 3) * (k + 4)) * (5 * m - 5 - k)
          - 2 * ((k * (k + 3)) * (5 * m - 4 - k))
          + (((k - 1) * k) * (5 * m - 3 - k))) := by
    have s1 : 5 * m - 5 - (k - 1) = 5 * m - 4 - k := by omega
    have s2 : 5 * m - 5 - (k - 2) = 5 * m - 3 - k := by omega
    rw [s1, s2]
    have t0 : (k + 1) * (k + 2) * (k + 3) * (k + 4) * (5 * m - 5 - k)
            = ((k + 1) * (k + 2)) * (((k + 3) * (k + 4)) * (5 * m - 5 - k)) := by simp only [Int.mul_assoc]
    have t1 : 2 * (k * (k + 1) * (k + 2) * (k + 3) * (5 * m - 4 - k))
            = ((k + 1) * (k + 2)) * (2 * ((k * (k + 3)) * (5 * m - 4 - k))) := by
      calc 2 * (k * (k + 1) * (k + 2) * (k + 3) * (5 * m - 4 - k))
          = 2 * (k * (((k + 1) * (k + 2)) * ((k + 3) * (5 * m - 4 - k)))) := by simp only [Int.mul_assoc]
      _ = 2 * (((k + 1) * (k + 2)) * (k * ((k + 3) * (5 * m - 4 - k)))) := by
            rw [Int.mul_left_comm k ((k + 1) * (k + 2))]
      _ = ((k + 1) * (k + 2)) * (2 * ((k * (k + 3)) * (5 * m - 4 - k))) := by
            rw [Int.mul_left_comm 2 ((k + 1) * (k + 2)), ← Int.mul_assoc k (k + 3)]
    have t2 : (k - 1) * k * (k + 1) * (k + 2) * (5 * m - 3 - k)
            = ((k + 1) * (k + 2)) * (((k - 1) * k) * (5 * m - 3 - k)) := by
      calc (k - 1) * k * (k + 1) * (k + 2) * (5 * m - 3 - k)
          = ((k - 1) * k) * (((k + 1) * (k + 2)) * (5 * m - 3 - k)) := by simp only [Int.mul_assoc]
      _ = ((k + 1) * (k + 2)) * (((k - 1) * k) * (5 * m - 3 - k)) := Int.mul_left_comm ((k - 1) * k) ((k + 1) * (k + 2)) _
    rw [t0, t1, t2, ← Int.mul_sub, ← Int.mul_add]
  rw [fac]
  have hcore : ((k + 3) * (k + 4)) * (5 * m - 5 - k)
      - 2 * ((k * (k + 3)) * (5 * m - 4 - k))
      + (((k - 1) * k) * (5 * m - 3 - k))
      = 20 * (3 * m - 3 - k) := by
    have p0 : (k + 3) * (k + 4) = k * k + 7 * k + 12 := by rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have p1 : k * (k + 3) = k * k + 3 * k := by rw [Int.mul_add, Int.mul_comm k 3]
    have p2 : (k - 1) * k = k * k - k := by rw [Int.sub_mul, Int.one_mul]
    rw [p0, p1, p2]
    have q0 : (k * k + 7 * k + 12) * (5 * m - 5 - k)
            = (k * k + 7 * k + 12) * (5 * m - 5) - (k * k * k + 7 * (k * k) + 12 * k) := by
      rw [Int.mul_sub]
      congr 1
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc 7 k k]
    have q1 : (k * k + 3 * k) * (5 * m - 4 - k)
            = (k * k + 3 * k) * (5 * m - 4) - (k * k * k + 3 * (k * k)) := by
      rw [Int.mul_sub]
      congr 1
      rw [Int.add_mul, Int.mul_assoc 3 k k]
    have q2 : (k * k - k) * (5 * m - 3 - k)
            = (k * k - k) * (5 * m - 3) - (k * k * k - k * k) := by
      rw [Int.mul_sub]
      congr 1
      rw [Int.sub_mul]
    rw [q0, q1, q2]
    have m0 : (k * k + 7 * k + 12) * (5 * m - 5)
            = 5 * (k * k * m) - 5 * (k * k) + 35 * (k * m) - 35 * k + 60 * m - 60 := by
      rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : k * k * (5 * m) = 5 * (k * k * m) := by rw [Int.mul_left_comm (k * k) 5 m, ← Int.mul_assoc 5]
      have a2 : 7 * k * (5 * m) = 35 * (k * m) := by
        calc 7 * k * (5 * m) = 7 * (k * (5 * m)) := Int.mul_assoc _ _ _
        _ = 7 * (5 * (k * m)) := by rw [Int.mul_left_comm k 5 m]
        _ = 35 * (k * m) := by rw [← Int.mul_assoc]; rfl
      omega
    have m1 : (k * k + 3 * k) * (5 * m - 4)
            = 5 * (k * k * m) - 4 * (k * k) + 15 * (k * m) - 12 * k := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
      have a1 : k * k * (5 * m) = 5 * (k * k * m) := by rw [Int.mul_left_comm (k * k) 5 m, ← Int.mul_assoc 5]
      have a2 : 3 * k * (5 * m) = 15 * (k * m) := by
        calc 3 * k * (5 * m) = 3 * (k * (5 * m)) := Int.mul_assoc _ _ _
        _ = 3 * (5 * (k * m)) := by rw [Int.mul_left_comm k 5 m]
        _ = 15 * (k * m) := by rw [← Int.mul_assoc]; rfl
      omega
    have m2 : (k * k - k) * (5 * m - 3)
            = 5 * (k * k * m) - 3 * (k * k) - 5 * (k * m) + 3 * k := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : k * k * (5 * m) = 5 * (k * k * m) := by rw [Int.mul_left_comm (k * k) 5 m, ← Int.mul_assoc 5]
      have a2 : k * (5 * m) = 5 * (k * m) := Int.mul_left_comm k 5 m
      omega
    rw [m0, m1, m2]; omega
  rw [hcore]
  calc (k + 1) * (k + 2) * (20 * (3 * m - 3 - k))
      = 20 * ((k + 1) * (k + 2) * (3 * m - 3 - k)) := Int.mul_left_comm ((k + 1) * (k + 2)) 20 _
  _ = 20 * (k + 1) * (k + 2) * (3 * m - 3 - k) := by simp only [Int.mul_assoc]
