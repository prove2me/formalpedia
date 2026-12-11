-- Prove2me | solution 2 for QuantumCoherenceGeometry.correlated_coherence_min_catalyst_cmax_cost
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:28:38.899868+00:00
-- url     : https://prove2.me/submissions/c17a2ffc-e080-4f50-83d6-af06908ab836

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (rp rt rc Z : Int)
    (hZ : 0 < Z) (hrp : 0 ≤ rp) (hlt : rp < rt)
    (hcap : Z * (Z + rt) ≤ (Z + rp) * (Z + rc)) :
    0 < rc := by
  by_cases hpos : 0 < rc
  · exact hpos
  · have hle : (Z + rp) * (Z + rc) ≤ (Z + rp) * Z := by
      have : 0 ≤ (Z + rp) * (-rc) := Int.mul_nonneg (by omega) (by omega)
      have hrew : (Z + rp) * Z - (Z + rp) * (Z + rc) = (Z + rp) * (-rc) := by grind
      omega
    have hlt2 : (Z + rp) * Z < Z * (Z + rt) := by
      have : 0 < Z * (rt - rp) := mul_pos_int hZ (by omega)
      have hrew : Z * (Z + rt) - (Z + rp) * Z = Z * (rt - rp) := by grind
      omega
    omega
