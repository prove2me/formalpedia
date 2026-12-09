-- Prove2me | solution 1 for QuantumDivergenceSynchronization.rp_any_power_fails_at_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:44:30.463658+00:00
-- url     : https://prove2.me/submissions/798614fc-467f-4fc9-8f57-7a34f9725087

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (D M N : Int) (hD : 0 < D) (hM : 0 < M) :
    (1 * M + 2 * N - 2 * M) * D - 2 * N * D = -(M * D) ∧
    (1 * M + 2 * N - 2 * M) * D - 2 * N * D < 0 := by
  have hid : (1 * M + 2 * N - 2 * M) * D - 2 * N * D = -(M * D) := by
    have h1 : 1 * M + 2 * N - 2 * M = 2 * N - M := by omega
    rw [h1, Int.sub_mul]
    omega
  have hp : 0 < M * D := mul_pos_of_pos M D hM hD
  exact ⟨hid, by omega⟩
