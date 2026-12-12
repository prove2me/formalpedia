-- Prove2me | solution 2 for StrongBMVStabilitySharp.l2_Am_interior_second_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:49:03.160574+00:00
-- url     : https://prove2.me/submissions/d98f1363-e8e2-4e23-af3f-7671a61a33b9

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
import Theorems.hex_71.hex_bb.Thm_StrongBMVStabilitySharp_l2_Bm_interior_second_diff
import Theorems.hex_0d.hex_4c.Thm_StrongBMVStabilitySharp_l2_palindromic_decomp_exact
import Theorems.hex_47.hex_f3.Thm_StrongBMVStabilitySharp_l2_palindromic_interior_second_diff

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m k : Int) :
    aNum m k - 2 * aNum m (k - 1) + aNum m (k - 2)
      = 20 * (k + 1) * (k * k - 6 * k * m + 5 * k + 3 * (m * m) - 9 * m + 6) := by
  have hD := l2_palindromic_interior_second_diff m k
  have hB := l2_Bm_interior_second_diff m k
  have hdec0 := l2_palindromic_decomp_exact m k
  have hdec1 := l2_palindromic_decomp_exact m (k - 1)
  have hdec2 := l2_palindromic_decomp_exact m (k - 2)
  have hbin : binom5Num k - 2 * binom5Num (k - 1) + binom5Num (k - 2)
            = 20 * (k + 1) * (k + 2) * (k + 3) := by
    unfold binom5Num
    have e1 : k - 1 + 1 = k := by omega
    have e2 : k - 1 + 2 = k + 1 := by omega
    have e3 : k - 1 + 3 = k + 2 := by omega
    have e4 : k - 1 + 4 = k + 3 := by omega
    have e5 : k - 1 + 5 = k + 4 := by omega
    have e6 : k - 2 + 1 = k - 1 := by omega
    have e7 : k - 2 + 2 = k := by omega
    have e8 : k - 2 + 3 = k + 1 := by omega
    have e9 : k - 2 + 4 = k + 2 := by omega
    have e10 : k - 2 + 5 = k + 3 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    have fac :
        (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5)
        - 2 * (k * (k + 1) * (k + 2) * (k + 3) * (k + 4))
        + (k - 1) * k * (k + 1) * (k + 2) * (k + 3)
        = ((k + 1) * (k + 2) * (k + 3)) * ((k + 4) * (k + 5) - 2 * (k * (k + 4)) + (k - 1) * k) := by
      have t0 : (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5)
              = ((k + 1) * (k + 2) * (k + 3)) * ((k + 4) * (k + 5)) := by simp only [Int.mul_assoc]
      have t1 : 2 * (k * (k + 1) * (k + 2) * (k + 3) * (k + 4))
              = ((k + 1) * (k + 2) * (k + 3)) * (2 * (k * (k + 4))) := by
        calc 2 * (k * (k + 1) * (k + 2) * (k + 3) * (k + 4))
            = 2 * (k * (((k + 1) * (k + 2) * (k + 3)) * (k + 4))) := by simp only [Int.mul_assoc]
        _ = 2 * (((k + 1) * (k + 2) * (k + 3)) * (k * (k + 4))) := by
              rw [Int.mul_left_comm k ((k + 1) * (k + 2) * (k + 3))]
        _ = ((k + 1) * (k + 2) * (k + 3)) * (2 * (k * (k + 4))) := Int.mul_left_comm 2 _ _
      have t2 : (k - 1) * k * (k + 1) * (k + 2) * (k + 3)
              = ((k + 1) * (k + 2) * (k + 3)) * ((k - 1) * k) := by
        calc (k - 1) * k * (k + 1) * (k + 2) * (k + 3)
            = ((k - 1) * k) * ((k + 1) * (k + 2) * (k + 3)) := by simp only [Int.mul_assoc]
        _ = ((k + 1) * (k + 2) * (k + 3)) * ((k - 1) * k) := Int.mul_comm _ _
      rw [t0, t1, t2, ← Int.mul_sub, ← Int.mul_add]
    rw [fac]
    have h20 : (k + 4) * (k + 5) - 2 * (k * (k + 4)) + (k - 1) * k = 20 := by
      have p0 : (k + 4) * (k + 5) = k * k + 9 * k + 20 := by rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have p1 : k * (k + 4) = k * k + 4 * k := by rw [Int.mul_add, Int.mul_comm k 4]
      have p2 : (k - 1) * k = k * k - k := by rw [Int.sub_mul, Int.one_mul]
      rw [p0, p1, p2]; omega
    rw [h20, Int.mul_comm _ 20]
    simp only [Int.mul_assoc]
  have hcombine :
      20 * (k + 1) * (k * k - 3 * k * m + 5 * k + 3 * (m * m) - 3 * m + 6)
      - 20 * (k + 1) * (k + 2) * (3 * m - 3 - k)
      - 20 * (k + 1) * (k + 2) * (k + 3)
      = 20 * (k + 1) * (k * k - 6 * k * m + 5 * k + 3 * (m * m) - 9 * m + 6) := by
    have f1 : 20 * (k + 1) * (k + 2) * (3 * m - 3 - k) + 20 * (k + 1) * (k + 2) * (k + 3)
            = 20 * (k + 1) * ((k + 2) * (3 * m)) := by
      rw [← Int.mul_add, Int.mul_assoc (20 * (k + 1))]
      congr 2; omega
    have f2 : (k + 2) * (3 * m) = 3 * k * m + 6 * m := by
      rw [Int.add_mul, Int.mul_left_comm k 3 m, ← Int.mul_assoc 3 k m]; omega
    have hsub : 20 * (k + 1) * (k * k - 3 * k * m + 5 * k + 3 * (m * m) - 3 * m + 6)
        - 20 * (k + 1) * (k + 2) * (3 * m - 3 - k)
        - 20 * (k + 1) * (k + 2) * (k + 3)
      = 20 * (k + 1) * (k * k - 3 * k * m + 5 * k + 3 * (m * m) - 3 * m + 6)
        - (20 * (k + 1) * (k + 2) * (3 * m - 3 - k) + 20 * (k + 1) * (k + 2) * (k + 3)) := by omega
    rw [hsub, f1, f2, ← Int.mul_sub]
    congr 1
    have h3 : 3 * k * m = 3 * (k * m) := Int.mul_assoc 3 k m
    have h6 : 6 * k * m = 6 * (k * m) := Int.mul_assoc 6 k m
    rw [h3, h6]; omega
  omega
