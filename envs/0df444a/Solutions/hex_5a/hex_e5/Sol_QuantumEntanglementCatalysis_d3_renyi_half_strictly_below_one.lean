-- Prove2me | solution 1 for QuantumEntanglementCatalysis.d3_renyi_half_strictly_below_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:31:55.982665+00:00
-- url     : https://prove2.me/submissions/7c797723-ae3f-4e6c-b823-427d3f8396b1

import Theorems.hex_f4.hex_d8.Thm_QuantumEntanglementCatalysis_mul_pos_int

open QuantumEntanglementCatalysis

theorem solution (a b : Int) (ha : 0 < a) (h12 : 12 * a < b) :
    (b - 2 * a) * (b - 2 * a) - 8 * a * b = b * b - 12 * a * b + 4 * a * a ∧
    8 * a * b < (b - 2 * a) * (b - 2 * a) := by
  have hb : 0 < b := by omega
  have h1 : 0 < b * (b - 12 * a) := mul_pos_int hb (by omega)
  have h2 : 0 < 4 * (a * a) := mul_pos_int (by omega) (mul_pos_int ha ha)
  have hident : (b - 2 * a) * (b - 2 * a) - 8 * a * b = b * (b - 12 * a) + 4 * (a * a) := by grind
  exact ⟨by grind, by omega⟩
