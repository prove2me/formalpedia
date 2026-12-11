-- Prove2me | solution 2 for QuantumImmunology.T17_burg_dissipation_cauchy_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:55:24.021838+00:00
-- url     : https://prove2.me/submissions/1bb266cf-8cb3-432b-ac05-c6cd0c4d491e

import Theorems.hex_85.hex_80.Thm_QuantumImmunology_sq_nonneg
import Theorems.hex_2f.hex_62.Thm_QuantumImmunology_sq_sub_eq

open QuantumImmunology

theorem solution (l1 l2 l3 : Int)
    (h1 : 0 < l1) (h2 : 0 < l2) (h3 : 0 < l3) :
    9 * (l1 * (l2 * l3)) ≤ (l1 + l2 + l3) * (l2 * l3 + l1 * l3 + l1 * l2) := by
  have s12 : 0 ≤ l3 * ((l1 - l2) * (l1 - l2)) := Int.mul_nonneg (by omega) (sq_nonneg (l1 - l2))
  have s23 : 0 ≤ l1 * ((l2 - l3) * (l2 - l3)) := Int.mul_nonneg (by omega) (sq_nonneg (l2 - l3))
  have s31 : 0 ≤ l2 * ((l3 - l1) * (l3 - l1)) := Int.mul_nonneg (by omega) (sq_nonneg (l3 - l1))
  have hid : (l1 + l2 + l3) * (l2 * l3 + l1 * l3 + l1 * l2) - 9 * (l1 * (l2 * l3))
      = l3 * ((l1 - l2) * (l1 - l2)) + l1 * ((l2 - l3) * (l2 - l3)) + l2 * ((l3 - l1) * (l3 - l1)) := by
    rw [sq_sub_eq, sq_sub_eq, sq_sub_eq]
    simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
    have a1 : l1 * (l2 * l3) = l1 * (l2 * l3) := rfl
    have a2 : l1 * (l1 * l3) = l3 * (l1 * l1) := by
      rw [← Int.mul_assoc l1 l1 l3, Int.mul_comm (l1 * l1) l3]
    have a3 : l1 * (l1 * l2) = l2 * (l1 * l1) := by
      rw [← Int.mul_assoc l1 l1 l2, Int.mul_comm (l1 * l1) l2]
    have a4 : l2 * (l2 * l3) = l3 * (l2 * l2) := by
      rw [← Int.mul_assoc l2 l2 l3, Int.mul_comm (l2 * l2) l3]
    have a5 : l2 * (l1 * l3) = l1 * (l2 * l3) := by
      rw [← Int.mul_assoc l2 l1 l3, Int.mul_comm l2 l1, Int.mul_assoc]
    have a6 : l2 * (l1 * l2) = l1 * (l2 * l2) := by
      rw [Int.mul_comm l1 l2, ← Int.mul_assoc l2 l2 l1, Int.mul_comm (l2 * l2) l1]
    have a7 : l3 * (l2 * l3) = l2 * (l3 * l3) := by
      rw [Int.mul_comm l2 l3, ← Int.mul_assoc l3 l3 l2, Int.mul_comm (l3 * l3) l2]
    have a8 : l3 * (l1 * l3) = l1 * (l3 * l3) := by
      rw [Int.mul_comm l1 l3, ← Int.mul_assoc l3 l3 l1, Int.mul_comm (l3 * l3) l1]
    have a9 : l3 * (l1 * l2) = l1 * (l2 * l3) := by
      rw [Int.mul_comm l3 (l1 * l2), Int.mul_assoc]
    have b1 : l3 * (2 * (l1 * l2)) = 2 * (l1 * (l2 * l3)) := by
      rw [Int.mul_comm l3, Int.mul_assoc 2, Int.mul_assoc l1 l2 l3]
    have b2 : l1 * (2 * (l2 * l3)) = 2 * (l1 * (l2 * l3)) := by
      rw [← Int.mul_assoc l1 2, Int.mul_comm l1 2, Int.mul_assoc 2 l1]
    have b3 : l2 * (2 * (l3 * l1)) = 2 * (l1 * (l2 * l3)) := by
      rw [← Int.mul_assoc l2 2, Int.mul_comm l2 2, Int.mul_assoc 2 l2, Int.mul_comm l3 l1,
          ← Int.mul_assoc l2 l1 l3, Int.mul_comm l2 l1, Int.mul_assoc l1 l2 l3]
    rw [a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3]
    omega
  omega
