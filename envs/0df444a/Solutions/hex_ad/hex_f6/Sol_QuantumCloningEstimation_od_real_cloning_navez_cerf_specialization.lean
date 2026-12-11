-- Prove2me | solution 1 for QuantumCloningEstimation.od_real_cloning_navez_cerf_specialization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:14:31.063518+00:00
-- url     : https://prove2.me/submissions/562cab06-6904-4a1e-a1de-9bc7fb52d37b

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int

open QuantumCloningEstimation

theorem solution (d : Int) (hd : 2 ≤ d) :
    (2 * 2 + d - 2) * (2 * 2 + d - 2) + 8 * 2 = d * d + 4 * d + 20 ∧
    2 * (d + 2) * (d + 3) - (d + 1) * (d + 6) = d * d + 3 * d + 6 ∧
    (d + 1) * (d + 1) * (d * d + 4 * d + 20)
      - (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6))
        * (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6))
      = 8 * (d - 1) * (d + 2) ∧
    (d + 1) * (d + 1) * (d * d + 4 * d + 20)
      > (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6))
        * (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6)) := by
  have hdiff : (d + 1) * (d + 1) * (d * d + 4 * d + 20)
      - (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6))
        * (2 * (d + 2) * (d + 3) - (d + 1) * (d + 6))
      = 8 * (d - 1) * (d + 2) := by grind
  have hpos : 0 < (d - 1) * (d + 2) := mul_pos_int (by omega) (by omega)
  have h8 : 8 * (d - 1) * (d + 2) = 8 * ((d - 1) * (d + 2)) := by grind
  exact ⟨by grind, by grind, hdiff, by omega⟩
