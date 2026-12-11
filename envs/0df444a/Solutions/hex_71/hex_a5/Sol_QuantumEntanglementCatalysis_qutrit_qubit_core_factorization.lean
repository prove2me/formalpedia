-- Prove2me | solution 1 for QuantumEntanglementCatalysis.qutrit_qubit_core_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:31:05.812006+00:00
-- url     : https://prove2.me/submissions/b3b6f4ba-4547-413d-b6d2-3b1d5a147d3e

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (D U S : Int)
    (hD : 0 < D) (hU0 : 0 ≤ U) (hS0 : 0 < S) (hSmax : S ≤ 2 * D - U) :
    (2 * D + S) * (2 * D - U) * (S + U) - 2 * S * D * (2 * D - U + S)
      = U * (2 * D * (2 * D - U) + S * (2 * D - U - S)) ∧
    0 ≤ (2 * D + S) * (2 * D - U) * (S + U) - 2 * S * D * (2 * D - U + S) := by
  have h2DU : 0 < 2 * D - U := by omega
  have h2DUS : 0 ≤ 2 * D - U - S := by omega
  have ht1 : 0 < 2 * D * (2 * D - U) := mul_pos_int (by omega) h2DU
  have ht2 : 0 ≤ S * (2 * D - U - S) := Int.mul_nonneg (by omega) h2DUS
  have hprod : 0 ≤ U * (2 * D * (2 * D - U) + S * (2 * D - U - S)) :=
    Int.mul_nonneg hU0 (by omega)
  have hident : (2 * D + S) * (2 * D - U) * (S + U) - 2 * S * D * (2 * D - U + S)
      = U * (2 * D * (2 * D - U) + S * (2 * D - U - S)) := by grind
  exact ⟨hident, by omega⟩
