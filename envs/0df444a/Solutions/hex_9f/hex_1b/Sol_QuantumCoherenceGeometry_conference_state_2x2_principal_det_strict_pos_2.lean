-- Prove2me | solution 2 for QuantumCoherenceGeometry.conference_state_2x2_principal_det_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:26:41.519155+00:00
-- url     : https://prove2.me/submissions/0390b232-d429-41ce-8b39-d5ee903c7e98

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d : Int) (hd : 3 ≤ d) :
    (d - 1) * (1 * 1) - 1 = d - 2 ∧
    0 < (d - 1) * (1 * 1) - 1 ∧
    0 < d * (1 * 1) - 1 ∧
    (d - 1) * (d - 1) - 1 = d * (d - 2) ∧
    0 < (d - 1) * (d - 1) - 1 := by
  have hperp : 0 < d * (d - 2) := mul_pos_int (by omega) (by omega)
  have hid : (d - 1) * (d - 1) - 1 = d * (d - 2) := by grind
  exact ⟨by omega, by omega, by omega, hid, by omega⟩
