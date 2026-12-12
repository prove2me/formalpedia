-- Prove2me | solution 1 for CernyMarkovCore.master_formula_universal_residue_at_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:38:41.01998+00:00
-- url     : https://prove2.me/submissions/96490524-6a49-4a6d-828f-c3894db6f9bf

import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (m d : Int) :
    masterPoly6 m d 1 1 = binom3x6 (m + d + 2) := by
  dsimp only [masterPoly6, binom3x6]
  simp only [Int.mul_one]
  have a1 : m + d + 2 - 1 = m + d + 1 := by omega
  have a2 : m + d + 2 - 2 = m + d := by omega
  have a3 : m + 1 - 1 = m := by omega
  have a4 : m + 1 - 2 = m - 1 := by omega
  have a5 : d + 2 - 1 = d + 1 := by omega
  have a6 : d + 2 - 2 = d := by omega
  rw [a1, a2, a3, a4, a5, a6]
  have lhs_exp :
      (m + 1) * m * (m - 1) + 3 * (m * (m - 1) + d * (m * m + 1))
      + 3 * (m * (d * d + 2 * d + 2) - d) + (d + 2) * (d + 1) * d
      = m * m * m + 3 * (m * m * d) + 3 * (m * d * d) + d * d * d
        + 3 * (m * m) + 6 * (m * d) + 3 * (d * d) + 2 * m + 2 * d := by
    have t1 : (m + 1) * m * (m - 1) = m * m * m - m := by
      simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    have t2 : 3 * (m * (m - 1) + d * (m * m + 1)) = 3 * (m * m) - 3 * m + 3 * (m * m * d) + 3 * d := by
      have c0 : d * (m * m) = m * m * d := Int.mul_comm _ _
      simp only [Int.mul_add, Int.mul_sub, Int.mul_one, c0]; omega
    have t3 : 3 * (m * (d * d + 2 * d + 2) - d) = 3 * (m * d * d) + 6 * (m * d) + 6 * m - 3 * d := by
      have c0 : m * (d * d) = m * d * d := (Int.mul_assoc _ _ _).symm
      have c1 : 3 * (m * (2 * d)) = 6 * (m * d) := by
        rw [Int.mul_comm 2 d, ← Int.mul_assoc m d 2, Int.mul_comm (m * d) 2, ← Int.mul_assoc]; rfl
      have c2 : 3 * (m * 2) = 6 * m := by
        rw [Int.mul_comm m 2, ← Int.mul_assoc]; rfl
      simp only [Int.mul_add, Int.mul_sub, c0, c1, c2]
    have t4 : (d + 2) * (d + 1) * d = d * d * d + 3 * (d * d) + 2 * d := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one]
      have : 2 * d * d = 2 * (d * d) := Int.mul_assoc _ _ _
      omega
    omega
  have rhs_exp :
      (m + d + 2) * (m + d + 1) * (m + d)
      = m * m * m + 3 * (m * m * d) + 3 * (m * d * d) + d * d * d
        + 3 * (m * m) + 6 * (m * d) + 3 * (d * d) + 2 * m + 2 * d := by
    have s0 : (m + d + 2) * (m + d + 1) = (m + d) * (m + d) + 3 * (m + d) + 2 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_one]; omega
    have s1 : (m + d) * (m + d) = m * m + 2 * (m * d) + d * d := by
      simp only [Int.add_mul, Int.mul_add]
      have : d * m = m * d := Int.mul_comm _ _
      omega
    rw [s0, s1]
    have s2 : (m * m + 2 * (m * d) + d * d) * (m + d)
        = m * m * m + 3 * (m * m * d) + 3 * (m * d * d) + d * d * d := by
      simp only [Int.add_mul, Int.mul_add]
      have e1 : 2 * (m * d) * m = 2 * (m * m * d) := by
        rw [Int.mul_assoc, Int.mul_assoc m d m, Int.mul_comm d m, ← Int.mul_assoc m m d]
      have e2 : d * d * m = m * d * d := by rw [Int.mul_comm (d * d) m, ← Int.mul_assoc]
      have e3 : 2 * (m * d) * d = 2 * (m * d * d) := Int.mul_assoc 2 (m * d) d
      omega
    have s3 : 3 * (m + d) * (m + d) = 3 * (m * m) + 6 * (m * d) + 3 * (d * d) := by
      rw [Int.mul_assoc 3, s1]
      have c1 : 3 * (2 * (m * d)) = 6 * (m * d) := by rw [← Int.mul_assoc]; rfl
      simp only [Int.mul_add, c1]
    simp only [Int.add_mul, s2, s3]
    omega
  rw [lhs_exp, rhs_exp]
