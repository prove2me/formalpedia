-- Prove2me | solution 2 for QuantumCoherenceGeometry.smio_rho_perp_asymptotic_boost_all_dm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:28:22.137592+00:00
-- url     : https://prove2.me/submissions/a06b7878-4d40-42db-9387-d5869866c5cb

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d m : Int)
    (hd : 3 ≤ d) (hm : 2 ≤ m) :
    m < d * (m - 1) ∧
    d * (m - 1) - m = (d - 2) * (m - 1) + (m - 2) := by
  have h1 : 0 < (d - 2) * (m - 1) := mul_pos_int (by omega) (by omega)
  have hid : d * (m - 1) - m = (d - 2) * (m - 1) + (m - 2) := by grind
  exact ⟨by omega, hid⟩
