-- Prove2me | solution 2 for QuantumCoherenceGeometry.smio_probabilistic_ceiling_strictly_below_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:27:42.442925+00:00
-- url     : https://prove2.me/submissions/8bfe287a-8f95-4a73-afb3-bd0ebe57a173

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (rp rt Z : Int)
    (hZ : 0 < Z) (hrp : 0 < rp) (hlt : rp < rt) :
    (Z + rp) * rt - rp * (Z + rt) = Z * (rt - rp) ∧
    rp * (Z + rt) < (Z + rp) * rt ∧
    0 < rp * (Z + rt) := by
  have h1 : 0 < Z * (rt - rp) := mul_pos_int hZ (by omega)
  have h2 : 0 < rp * (Z + rt) := mul_pos_int hrp (by omega)
  have hid : (Z + rp) * rt - rp * (Z + rt) = Z * (rt - rp) := by grind
  exact ⟨hid, by omega, h2⟩
