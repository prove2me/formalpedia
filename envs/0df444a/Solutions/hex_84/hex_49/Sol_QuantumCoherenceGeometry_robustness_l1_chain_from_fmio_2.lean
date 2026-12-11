-- Prove2me | solution 2 for QuantumCoherenceGeometry.robustness_l1_chain_from_fmio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:26:08.256713+00:00
-- url     : https://prove2.me/submissions/16ec4286-fee1-47ca-bab3-8c7acde2146d

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d c f r : Int)
    (hd : 3 ≤ d) (hr : 0 < r) (hchain : c ≤ 2 * (d - 1) * f) (hrob : 2 * f ≤ r) :
    c ≤ (d - 1) * r ∧
    r < (d - 1) * r ∧
    (d - 1) * r - r = (d - 2) * r := by
  have h1 : 0 ≤ (d - 1) * (r - 2 * f) := Int.mul_nonneg (by omega) (by omega)
  have hrew1 : (d - 1) * r - 2 * (d - 1) * f = (d - 1) * (r - 2 * f) := by grind
  have hpos : 0 < (d - 2) * r := mul_pos_int (by omega) hr
  have hrew2 : (d - 1) * r - r = (d - 2) * r := by grind
  exact ⟨by omega, by omega, hrew2⟩
