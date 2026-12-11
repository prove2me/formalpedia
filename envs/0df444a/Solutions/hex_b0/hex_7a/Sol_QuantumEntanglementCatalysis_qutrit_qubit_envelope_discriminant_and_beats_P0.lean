-- Prove2me | solution 1 for QuantumEntanglementCatalysis.qutrit_qubit_envelope_discriminant_and_beats_P0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:31:22.456155+00:00
-- url     : https://prove2.me/submissions/db24a939-f79a-40d7-84df-8919a70301dc

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (a b : Int)
    (ha : 0 < a) (hab : a ≤ b) :
    a * a + 8 * a * (2 * b - a) = 16 * a * b - 7 * a * a ∧
    0 < 16 * a * b - 7 * a * a ∧
    (16 * a * b - 7 * a * a) - (3 * a) * (3 * a) = 16 * a * (b - a) ∧
    (a < b → (3 * a) * (3 * a) < 16 * a * b - 7 * a * a) := by
  have ha2 : 0 < a * a := mul_pos_int ha ha
  have hdiff_nn : 0 ≤ a * (b - a) := Int.mul_nonneg (by omega) (by omega)
  have hdisc_pos : 16 * a * b - 7 * a * a = 9 * (a * a) + 16 * (a * (b - a)) := by grind
  refine ⟨by grind, by omega, by grind, ?_⟩
  intro hlt
  have hpos : 0 < 16 * a * (b - a) := mul_pos_int (by omega) (by omega)
  have hident : (16 * a * b - 7 * a * a) - (3 * a) * (3 * a) = 16 * a * (b - a) := by grind
  omega
