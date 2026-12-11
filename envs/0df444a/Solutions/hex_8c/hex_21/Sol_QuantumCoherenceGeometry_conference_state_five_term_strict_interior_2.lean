-- Prove2me | solution 2 for QuantumCoherenceGeometry.conference_state_five_term_strict_interior
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:25:51.681352+00:00
-- url     : https://prove2.me/submissions/24e88099-fe71-4c4c-98f6-ff4b56aac06d

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d : Int) (hd : 3 ≤ d) :
    4 * (d - 1) * (d - 1) - 4 * (d - 1) = 4 * ((d - 1) * (d - 2)) ∧
    4 * (d - 1) < 4 * (d - 1) * (d - 1) ∧
    4 < 4 * (d - 1) := by
  have h1 : 0 < (d - 1) * (d - 2) := mul_pos_int (by omega) (by omega)
  have hid : 4 * (d - 1) * (d - 1) - 4 * (d - 1) = 4 * ((d - 1) * (d - 2)) := by grind
  exact ⟨hid, by omega, by omega⟩
