-- Prove2me | solution 1 for QuantumEntanglementCatalysis.qubit_catalysis_beats_2copy_all_P0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:34:56.020588+00:00
-- url     : https://prove2.me/submissions/5ff2c569-d8b9-497e-af25-832436ad560c

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int
import Theorems.hex_ea.hex_55.Thm_QuantumEntanglementCatalysis_sq_nonneg_int

open QuantumEntanglementCatalysis

theorem solution (a b : Int)
    (ha : 0 < a) (hlt : a < b) :
    9 * (16 * a * b - 7 * a * a) * (b * b) - (13 * a * b - 4 * a * a) * (13 * a * b - 4 * a * a)
      = 8 * a * (b - a) * (18 * b * b - 11 * a * b + 2 * a * a) ∧
    0 < 18 * b * b - 11 * a * b + 2 * a * a ∧
    (13 * a * b - 4 * a * a) * (13 * a * b - 4 * a * a)
      < 9 * (16 * a * b - 7 * a * a) * (b * b) := by
  have hb : 0 < b := by omega
  have hquad : 0 < 18 * b * b - 11 * a * b + 2 * a * a := by
    have hsq : 0 ≤ (4 * a - 11 * b) * (4 * a - 11 * b) := sq_nonneg_int (4 * a - 11 * b)
    have hb2 : 0 < b * b := mul_pos_int hb hb
    have h8 : 8 * (18 * b * b - 11 * a * b + 2 * a * a)
        = (4 * a - 11 * b) * (4 * a - 11 * b) + 23 * (b * b) := by grind
    omega
  have hpos1 : 0 < 8 * a * (b - a) := mul_pos_int (by omega) (by omega)
  have hpos2 : 0 < (8 * a * (b - a)) * (18 * b * b - 11 * a * b + 2 * a * a) :=
    mul_pos_int hpos1 hquad
  have hident : 9 * (16 * a * b - 7 * a * a) * (b * b)
      - (13 * a * b - 4 * a * a) * (13 * a * b - 4 * a * a)
      = (8 * a * (b - a)) * (18 * b * b - 11 * a * b + 2 * a * a) := by grind
  exact ⟨by grind, hquad, by omega⟩
