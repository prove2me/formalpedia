-- Prove2me | solution 2 for QuantumCoherenceGeometry.sio_factor_width2_amgm_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:26:24.83278+00:00
-- url     : https://prove2.me/submissions/7a7204d2-4a64-479c-94ec-9b11c5c7130b

import Theorems.hex_e9.hex_a2.Thm_QuantumCoherenceGeometry_sq_nonneg_int

open QuantumCoherenceGeometry

theorem solution (wab wba : Int) :
    (wab + wba) * (wab + wba) - 4 * wab * wba = (wab - wba) * (wab - wba) ∧
    4 * wab * wba ≤ (wab + wba) * (wab + wba) := by
  have hsq : 0 ≤ (wab - wba) * (wab - wba) := sq_nonneg_int (wab - wba)
  have hid : (wab + wba) * (wab + wba) - 4 * wab * wba = (wab - wba) * (wab - wba) := by grind
  exact ⟨hid, by omega⟩
