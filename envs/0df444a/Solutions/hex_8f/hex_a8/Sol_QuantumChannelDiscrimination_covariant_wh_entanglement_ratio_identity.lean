-- Prove2me | solution 1 for QuantumChannelDiscrimination.covariant_wh_entanglement_ratio_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:08:38.225632+00:00
-- url     : https://prove2.me/submissions/d98443f5-ceec-4cde-97ea-b2b390e65079

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem solution (d q D : Int) (hd : 2 ≤ d) (hqD : q < D) :
    0 < 2 * (D - q) * (d - 1) ∧
    D * (d + 1) - 2 * (D - q) * (d - 1) < D * (d + 1) := by
  have hpos : 0 < 2 * (D - q) * (d - 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨hpos, by omega⟩
