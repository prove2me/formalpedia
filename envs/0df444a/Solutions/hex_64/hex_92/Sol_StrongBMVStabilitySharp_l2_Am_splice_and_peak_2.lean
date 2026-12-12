-- Prove2me | solution 2 for StrongBMVStabilitySharp.l2_Am_splice_and_peak
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:49:31.248523+00:00
-- url     : https://prove2.me/submissions/bc8bd6fa-8d98-4e35-815a-c8844fd4c3a9

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m : Int) :
    aNum m (m - 3) = binom5Num (m - 3) ∧
    binom5Num (m - 4) - 2 * binom5Num (m - 3) + aNum m (m - 4)
      = -40 * m * (m - 1) * (m - 2) := by
  have h1 : aNum m (m - 3) = binom5Num (m - 3) := by
    unfold aNum binom5Num
    have e1 : m - 3 + 4 = m + 1 := by omega
    have e2 : m - 3 + 5 = m + 2 := by omega
    rw [e1, e2, Int.mul_assoc ((m - 3 + 1) * (m - 3 + 2) * (m - 3 + 3))]
    congr 1
    have s1 : (m - 3) * (m - 3) = m * m - 6 * m + 9 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have s2 : 10 * (m - 3) * m = 10 * (m * m) - 30 * m := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc]; omega
    have s3 : (m + 1) * (m + 2) = m * m + 3 * m + 2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [s1, s2, s3]; omega
  refine ⟨h1, ?_⟩
  unfold aNum binom5Num
  have e1 : m - 4 + 1 = m - 3 := by omega
  have e2 : m - 4 + 2 = m - 2 := by omega
  have e3 : m - 4 + 3 = m - 1 := by omega
  have e4 : m - 4 + 4 = m := by omega
  have e5 : m - 4 + 5 = m + 1 := by omega
  have e6 : m - 3 + 1 = m - 2 := by omega
  have e7 : m - 3 + 2 = m - 1 := by omega
  have e8 : m - 3 + 3 = m := by omega
  have e9 : m - 3 + 4 = m + 1 := by omega
  have e10 : m - 3 + 5 = m + 2 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  have qa : (m - 4) * (m - 4) - 10 * (m - 4) * m + 9 * (m - 4) + 10 * (m * m) - 30 * m + 20
          = m * m + 11 * m := by
    have s1 : (m - 4) * (m - 4) = m * m - 8 * m + 16 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have s2 : 10 * (m - 4) * m = 10 * (m * m) - 40 * m := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc]; omega
    rw [s1, s2]; omega
  rw [qa]
  have fac :
      (m - 3) * (m - 2) * (m - 1) * m * (m + 1)
      - 2 * ((m - 2) * (m - 1) * m * (m + 1) * (m + 2))
      + (m - 3) * (m - 2) * (m - 1) * (m * m + 11 * m)
      = (m - 1) * (
          (m - 2) * ((m - 3) * (m * (m + 1)) - 2 * (m * ((m + 1) * (m + 2))) + (m - 3) * (m * m + 11 * m))) := by
    have t0 : (m - 3) * (m - 2) * (m - 1) * m * (m + 1)
            = (m - 1) * ((m - 2) * ((m - 3) * (m * (m + 1)))) := by
      calc (m - 3) * (m - 2) * (m - 1) * m * (m + 1)
          = (m - 3) * ((m - 2) * ((m - 1) * (m * (m + 1)))) := by simp only [Int.mul_assoc]
      _ = (m - 3) * ((m - 1) * ((m - 2) * (m * (m + 1)))) := by rw [Int.mul_left_comm (m - 2) (m - 1)]
      _ = (m - 1) * ((m - 3) * ((m - 2) * (m * (m + 1)))) := Int.mul_left_comm (m - 3) (m - 1) _
      _ = (m - 1) * ((m - 2) * ((m - 3) * (m * (m + 1)))) := by rw [Int.mul_left_comm (m - 3) (m - 2)]
    have t1 : 2 * ((m - 2) * (m - 1) * m * (m + 1) * (m + 2))
            = (m - 1) * ((m - 2) * (2 * (m * ((m + 1) * (m + 2))))) := by
      calc 2 * ((m - 2) * (m - 1) * m * (m + 1) * (m + 2))
          = 2 * ((m - 2) * ((m - 1) * (m * ((m + 1) * (m + 2))))) := by simp only [Int.mul_assoc]
      _ = 2 * ((m - 1) * ((m - 2) * (m * ((m + 1) * (m + 2))))) := by rw [Int.mul_left_comm (m - 2) (m - 1)]
      _ = (m - 1) * (2 * ((m - 2) * (m * ((m + 1) * (m + 2))))) := Int.mul_left_comm 2 (m - 1) _
      _ = (m - 1) * ((m - 2) * (2 * (m * ((m + 1) * (m + 2))))) := by rw [Int.mul_left_comm 2 (m - 2)]
    have t2 : (m - 3) * (m - 2) * (m - 1) * (m * m + 11 * m)
            = (m - 1) * ((m - 2) * ((m - 3) * (m * m + 11 * m))) := by
      calc (m - 3) * (m - 2) * (m - 1) * (m * m + 11 * m)
          = (m - 3) * ((m - 2) * ((m - 1) * (m * m + 11 * m))) := by simp only [Int.mul_assoc]
      _ = (m - 3) * ((m - 1) * ((m - 2) * (m * m + 11 * m))) := by rw [Int.mul_left_comm (m - 2) (m - 1)]
      _ = (m - 1) * ((m - 3) * ((m - 2) * (m * m + 11 * m))) := Int.mul_left_comm (m - 3) (m - 1) _
      _ = (m - 1) * ((m - 2) * ((m - 3) * (m * m + 11 * m))) := by rw [Int.mul_left_comm (m - 3) (m - 2)]
    rw [t0, t1, t2, ← Int.mul_sub, ← Int.mul_add, ← Int.mul_sub, ← Int.mul_add]
  rw [fac]
  have hsum : (m - 3) * (m * (m + 1)) - 2 * (m * ((m + 1) * (m + 2))) + (m - 3) * (m * m + 11 * m)
            = -(40 * m) := by
    have p1 : m * (m + 1) = m * m + m := by rw [Int.mul_add, Int.mul_one]
    have p2 : (m + 1) * (m + 2) = m * m + 3 * m + 2 := by rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have p3 : m * (m * m + 3 * m + 2) = m * m * m + 3 * (m * m) + 2 * m := by
      rw [Int.mul_add, Int.mul_add, Int.mul_left_comm m 3 m, ← Int.mul_assoc m m m]; omega
    have p4 : (m - 3) * (m * m + m) + (m - 3) * (m * m + 11 * m) = (m - 3) * (2 * (m * m) + 12 * m) := by
      rw [← Int.mul_add]; congr 1; omega
    have p5 : (m - 3) * (2 * (m * m) + 12 * m) = 2 * (m * m * m) + 6 * (m * m) - 36 * m := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add]
      have a1 : m * (2 * (m * m)) = 2 * (m * m * m) := by rw [Int.mul_left_comm m 2, ← Int.mul_assoc m m m]
      have a2 : m * (12 * m) = 12 * (m * m) := Int.mul_left_comm m 12 m
      omega
    rw [p1, p2, p3]
    have hre : (m - 3) * (m * m + m) - 2 * (m * m * m + 3 * (m * m) + 2 * m) + (m - 3) * (m * m + 11 * m)
             = ((m - 3) * (m * m + m) + (m - 3) * (m * m + 11 * m)) - 2 * (m * m * m + 3 * (m * m) + 2 * m) := by omega
    rw [hre, p4, p5]; omega
  rw [hsum]
  calc (m - 1) * ((m - 2) * -(40 * m))
      = -(40 * m) * (m - 1) * (m - 2) := by
        rw [Int.mul_comm (m - 2) (-(40 * m)), Int.mul_left_comm (m - 1) (-(40 * m)), ← Int.mul_assoc]
  _ = -40 * m * (m - 1) * (m - 2) := by
        rw [← Int.neg_mul 40 m]
