-- Prove2me | solution 1 for QuantumIonChannels.T06_classical_boltzmann_quarter_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:15:47.237505+00:00
-- url     : https://prove2.me/submissions/d1dd4575-46c0-4e87-9085-a3cf1eaf492e

import Theorems.hex_5a.hex_be.Thm_QuantumIonChannels_sq_nonneg

open QuantumIonChannels

theorem solution (N D : Int) :
    4 * N * (D - N) ≤ D * D := by
  have hsq : (D - 2 * N) * (D - 2 * N) ≥ 0 := sq_nonneg (D - 2 * N)
  have hexp : (D - 2 * N) * (D - 2 * N) = D * D - 4 * (N * D) + 4 * (N * N) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have h1 : D * (2 * N) = 2 * (N * D) := by rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc, Int.mul_comm D N]
    have h2 : 2 * (N * (2 * N)) = 4 * (N * N) := by
      rw [← Int.mul_assoc N 2 N, Int.mul_comm N 2, Int.mul_assoc 2 N N, ← Int.mul_assoc 2 2]
      rfl
    rw [h1, h2]
    omega
  have hlhs : 4 * N * (D - N) = 4 * (N * D) - 4 * (N * N) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  rw [hlhs]
  omega
