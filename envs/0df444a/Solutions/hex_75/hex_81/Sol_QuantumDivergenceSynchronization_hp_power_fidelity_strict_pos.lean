-- Prove2me | solution 1 for QuantumDivergenceSynchronization.hp_power_fidelity_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:44:01.950846+00:00
-- url     : https://prove2.me/submissions/ec1847b8-45f8-46e4-9469-b72c52b779bb

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (D U M N : Int)
    (hU : 0 < U) (hUD : U < D) (hM : 0 < M) (hMN : 0 < M + N) :
    (4 * M + 2 * N - 2 * M) * D - 2 * N * U = 2 * (M * U + (M + N) * (D - U)) ∧
    0 < 2 * (M * U + (M + N) * (D - U)) := by
  have hid : (4 * M + 2 * N - 2 * M) * D - 2 * N * U = 2 * (M * U + (M + N) * (D - U)) := by
    simp only [Int.add_mul, Int.mul_sub, Int.mul_add]
    have h1 : 4 * M + 2 * N - 2 * M = 2 * M + 2 * N := by omega
    rw [h1]
    simp only [Int.add_mul, Int.mul_assoc]
    omega
  have hp1 : 0 < M * U := mul_pos_of_pos M U hM hU
  have hp2 : 0 < (M + N) * (D - U) := mul_pos_of_pos (M + N) (D - U) hMN (by omega)
  exact ⟨hid, by omega⟩
