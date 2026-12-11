-- Prove2me | solution 1 for QuantumEntanglementCatalysis.multicopy_3copy_nonmonotonicity_below_P0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:34:39.536696+00:00
-- url     : https://prove2.me/submissions/f9f5da19-4165-400d-b41f-0214665696cb

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (a b : Int)
    (ha : 0 < a) (h12 : 12 * a ≤ b) :
    (2 * a * b * b) - 8 * (3 * a * a * b - 2 * a * a * a)
      = 2 * a * (b * b - 12 * a * b + 8 * a * a) ∧
    8 * (3 * a * a * b - 2 * a * a * a) < 2 * a * b * b := by
  have hb : 0 < b := by omega
  have ha2 : 0 < a * a := mul_pos_int ha ha
  have h1 : 0 ≤ b * (b - 12 * a) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 < 2 * a * (b * (b - 12 * a) + 8 * (a * a)) :=
    mul_pos_int (by omega) (by omega)
  have hident : (2 * a * b * b) - 8 * (3 * a * a * b - 2 * a * a * a)
      = 2 * a * (b * (b - 12 * a) + 8 * (a * a)) := by grind
  exact ⟨by grind, by omega⟩
