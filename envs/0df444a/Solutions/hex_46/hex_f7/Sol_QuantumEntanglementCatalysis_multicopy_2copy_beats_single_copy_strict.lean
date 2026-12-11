-- Prove2me | solution 1 for QuantumEntanglementCatalysis.multicopy_2copy_beats_single_copy_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:34:28.332475+00:00
-- url     : https://prove2.me/submissions/c11d569b-9969-4332-873e-dd5b0c941b0d

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (a b : Int)
    (ha : 0 < a) (hlt : a < b) :
    (4 * a * b - a * a) - 3 * a * b = a * (b - a) ∧
    3 * a * b < 4 * a * b - a * a ∧
    3 * a * a < 3 * a * b := by
  have h1 : 0 < a * (b - a) := mul_pos_int ha (by omega)
  have h2 : (4 * a * b - a * a) - 3 * a * b = a * (b - a) := by grind
  have h3 : 3 * a * b - 3 * a * a = 3 * (a * (b - a)) := by grind
  exact ⟨h2, by omega, by omega⟩
