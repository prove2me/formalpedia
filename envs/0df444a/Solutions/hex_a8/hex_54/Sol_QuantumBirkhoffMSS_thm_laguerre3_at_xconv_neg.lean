-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_laguerre3_at_xconv_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:39:38.538264+00:00
-- url     : https://prove2.me/submissions/67d83cce-610f-45d2-b43c-adacaec86546

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (m : Int) (hm : 2 ≤ m) :
    (m + 2) * (m + 2) * (m + 2) - 3 * m * ((m + 2) * (m + 2)) +
    3 * m * ((m - 1) * (m + 2)) - m * ((m - 1) * (m - 2)) < 0 := by
  have h1 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm m 2]; omega
  have h1c : (m + 2) * (m + 2) * (m + 2) = m * m * m + 6 * (m * m) + 12 * m + 8 := by
    rw [h1, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have a1 : 4 * m * m = 4 * (m * m) := Int.mul_assoc 4 m m
    have a2 : m * m * 2 = 2 * (m * m) := Int.mul_comm (m * m) 2
    rw [a1, a2]; omega
  have h2 : 3 * m * ((m + 2) * (m + 2)) = 3 * (m * m * m) + 12 * (m * m) + 12 * m := by
    rw [h1, Int.mul_add, Int.mul_add]
    have a1 : 3 * m * (m * m) = 3 * (m * m * m) := by rw [Int.mul_assoc, Int.mul_assoc]
    have a2 : 3 * m * (4 * m) = 12 * (m * m) := by
      rw [Int.mul_assoc 3 m (4 * m), Int.mul_comm m (4 * m), Int.mul_assoc 4 m m,
          ← Int.mul_assoc 3 4 (m * m)]; rfl
    rw [a1, a2]; omega
  have h3 : 3 * m * ((m - 1) * (m + 2)) = 3 * (m * m * m) + 3 * (m * m) - 6 * m := by
    have t : (m - 1) * (m + 2) = m * m + m - 2 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_comm m 2]; omega
    rw [t, Int.mul_sub, Int.mul_add]
    have a1 : 3 * m * (m * m) = 3 * (m * m * m) := by rw [Int.mul_assoc, Int.mul_assoc]
    have a2 : 3 * m * m = 3 * (m * m) := Int.mul_assoc 3 m m
    rw [a1, a2]; omega
  have h4 : m * ((m - 1) * (m - 2)) = m * m * m - 3 * (m * m) + 2 * m := by
    have t : (m - 1) * (m - 2) = m * m - 3 * m + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_comm m 2]; omega
    rw [t, Int.mul_add, Int.mul_sub]
    have a1 : m * (m * m) = m * m * m := (Int.mul_assoc m m m).symm
    have a2 : m * (3 * m) = 3 * (m * m) := by rw [Int.mul_comm, Int.mul_assoc]
    rw [a1, a2]; omega
  rw [h1c, h2, h3, h4]; omega
