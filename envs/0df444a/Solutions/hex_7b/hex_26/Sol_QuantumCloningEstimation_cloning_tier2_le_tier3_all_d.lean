-- Prove2me | solution 1 for QuantumCloningEstimation.cloning_tier2_le_tier3_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:17:20.206241+00:00
-- url     : https://prove2.me/submissions/bdfbb1dd-d1d2-4c4b-aa6c-3ac94f38a35f

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int

open QuantumCloningEstimation

theorem solution (d : Int) (hd : 2 ≤ d) :
    let Rp := d * d + 4 * d - 4
    let Rr := d * d + 4 * d + 20
    ((d + 2) * (d + 2) * Rp - d * d * Rr - 4 * (d - 2) * (d - 2) = 4 * (d - 2) * (d * d + 4)) ∧
    (d * d * Rr - (d * d + 4) * (d * d + 4) = 4 * (d - 1) * (d + 2) * (d + 2)) ∧
    (0 < 4 * (d - 1) * (d + 2) * (d + 2)) := by
  dsimp only
  have h1 : 0 < 4 * (d - 1) * (d + 2) := mul_pos_int (by omega) (by omega)
  have h2 : 0 < 4 * (d - 1) * (d + 2) * (d + 2) := mul_pos_int h1 (by omega)
  exact ⟨by grind, by grind, h2⟩
