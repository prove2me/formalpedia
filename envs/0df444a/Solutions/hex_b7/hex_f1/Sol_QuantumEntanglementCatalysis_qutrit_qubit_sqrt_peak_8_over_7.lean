-- Prove2me | solution 1 for QuantumEntanglementCatalysis.qutrit_qubit_sqrt_peak_8_over_7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:31:39.2112+00:00
-- url     : https://prove2.me/submissions/6740f833-4faa-45b3-8556-a38dcdb0df17

import Theorems.hex_ea.hex_55.Thm_QuantumEntanglementCatalysis_sq_nonneg_int

open QuantumEntanglementCatalysis

theorem solution (a b : Int) (ha : 0 < a) (hab : a ≤ b) :
    0 < 16 * b - 7 * a ∧
    (16 * b + 42 * a) * (16 * b + 42 * a) - 196 * a * (16 * b - 7 * a)
      = 64 * (7 * a - 2 * b) * (7 * a - 2 * b) ∧
    196 * a * (16 * b - 7 * a) ≤ (16 * b + 42 * a) * (16 * b + 42 * a) ∧
    16 * 2 * 7 - 7 * 2 * 2 = 14 * 14 := by
  have hsq : 0 ≤ (7 * a - 2 * b) * (7 * a - 2 * b) := sq_nonneg_int (7 * a - 2 * b)
  have hident : (16 * b + 42 * a) * (16 * b + 42 * a) - 196 * a * (16 * b - 7 * a)
      = 64 * ((7 * a - 2 * b) * (7 * a - 2 * b)) := by grind
  exact ⟨by omega, by grind, by omega, by omega⟩
