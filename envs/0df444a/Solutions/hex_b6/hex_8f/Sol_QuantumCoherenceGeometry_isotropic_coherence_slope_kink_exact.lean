-- Prove2me | solution 1 for QuantumCoherenceGeometry.isotropic_coherence_slope_kink_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:25:35.018536+00:00
-- url     : https://prove2.me/submissions/3e1ee37c-72d1-43ac-81f7-bf23402cf699

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d p q Z : Int)
    (hd : 3 ≤ d) (hq : 0 < q) (hZ : 0 < Z) :
    (Z + (d - 1) * p) + (d - 1) * (Z - p) = d * Z ∧
    0 < d * Z ∧
    (d - 1) * q - q = (d - 2) * q ∧
    q < (d - 1) * q := by
  have hdZ : 0 < d * Z := mul_pos_int (by omega) hZ
  have hdiff : 0 < (d - 2) * q := mul_pos_int (by omega) hq
  have hrew : (d - 1) * q - q = (d - 2) * q := by grind
  exact ⟨by grind, hdZ, hrew, by omega⟩
