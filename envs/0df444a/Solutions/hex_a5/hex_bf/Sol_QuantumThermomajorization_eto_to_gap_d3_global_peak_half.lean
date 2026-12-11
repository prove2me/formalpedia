-- Prove2me | solution 1 for QuantumThermomajorization.eto_to_gap_d3_global_peak_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:27:54.938998+00:00
-- url     : https://prove2.me/submissions/a73fc9bf-3353-45dc-a38d-6078ace065aa

import Theorems.hex_4d.hex_cd.Thm_QuantumThermomajorization_sq_nonneg_int

open QuantumThermomajorization

theorem solution (g1 g2 g3 Z : Int)
    (hsum : g1 + g2 + g3 = Z) (hg3 : 0 < g3) (h32 : g3 ≤ g2) (h21 : g2 ≤ g1) :
    -- Regime 1 (2*g1 >= Z): g2 + g3 = Z - g1, so 4*g2*g3 = (Z - g1)^2 - (g2 - g3)^2, hence
    -- g1^2 - 4*g2*g3 = (g2 - g3)^2 + g1^2 - (Z - g1)^2 = (g2 - g3)^2 + Z*(2*g1 - Z)!
    (2 * g1 ≥ Z → 4 * g2 * g3 ≤ g1 * g1) ∧
    (g1 * g1 - 4 * g2 * g3 = (g2 - g3) * (g2 - g3) + Z * (2 * g1 - Z)) ∧
    -- Regime 2 (2*g1 <= Z): (g1 - g2) + (g1 - g3) = 3*g1 - Z <= g1, so
    -- g1^2 - 4*(g1 - g2)*(g1 - g3) = (g2 - g3)^2 + (Z - 2*g1)*(4*g1 - Z) >= 0!
    -- (Note 3*g1 >= g1 + g2 + g3 = Z => 4*g1 - Z >= g1 > 0!)
    (2 * g1 ≤ Z → 4 * (g1 - g2) * (g1 - g3) ≤ g1 * g1) ∧
    (g1 * g1 - 4 * (g1 - g2) * (g1 - g3) = (g2 - g3) * (g2 - g3) + (Z - 2 * g1) * (4 * g1 - Z)) := by
  have hsq : 0 ≤ (g2 - g3) * (g2 - g3) := sq_nonneg_int (g2 - g3)
  have hZ : 0 < Z := by omega
  have h4g1Z : 0 < 4 * g1 - Z := by omega
  have hid1 : g1 * g1 - 4 * g2 * g3 = (g2 - g3) * (g2 - g3) + Z * (2 * g1 - Z) := by grind
  have hid2 : g1 * g1 - 4 * (g1 - g2) * (g1 - g3)
      = (g2 - g3) * (g2 - g3) + (Z - 2 * g1) * (4 * g1 - Z) := by grind
  refine ⟨?_, hid1, ?_, hid2⟩
  · intro hge
    have hnn : 0 ≤ Z * (2 * g1 - Z) := Int.mul_nonneg (by omega) (by omega)
    omega
  · intro hle
    have hnn : 0 ≤ (Z - 2 * g1) * (4 * g1 - Z) := Int.mul_nonneg (by omega) (by omega)
    omega
