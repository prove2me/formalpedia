-- Prove2me | solution 1 for QuantumDivergenceSynchronization.cp_vs_hp_log_fidelity_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:44:42.218427+00:00
-- url     : https://prove2.me/submissions/3c1ffb54-0f5e-4787-aeba-7fd6c68945a1

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (D U : Int) (hU : 0 < U) :
    ((2 * D - 2 * U) * U + 2 * U * (D - U) * (-1) = 0) ∧
    ((4 * D - 2 * U) * U + 2 * U * (D - U) * (-1) = 2 * (D * U)) ∧
    (0 < D → 0 < 2 * (D * U)) := by
  have hcp : (2 * D - 2 * U) * U + 2 * U * (D - U) * (-1) = 0 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_one]
    have hc : U * D = D * U := Int.mul_comm U D
    rw [Int.mul_assoc 2 U D, hc, ← Int.mul_assoc 2 D U]
    omega
  have hhp : (4 * D - 2 * U) * U + 2 * U * (D - U) * (-1) = 2 * (D * U) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_one]
    have hc : U * D = D * U := Int.mul_comm U D
    rw [Int.mul_assoc 2 U D, hc, Int.mul_assoc 4 D U]
    omega
  exact ⟨hcp, hhp, fun hD => by have := mul_pos_of_pos D U hD hU; omega⟩
