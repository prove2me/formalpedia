-- Prove2me | solution 2 for QuantumMetrologyGeometry.depolarizing_no_ancilla_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:31:29.465627+00:00
-- url     : https://prove2.me/submissions/f6e07328-f7ff-44cc-9e47-0ef985cb7513

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
import Theorems.hex_60.hex_09.Thm_QuantumMetrologyGeometry_int_mul_self_nonneg

open QuantumMetrologyGeometry

theorem solution (c1 c2 : Int) :
    4 * c1 * c2 ≤ (c1 + c2) * (c1 + c2) ∧
    (c1 + c2) * (c1 + c2) - 4 * c1 * c2 = (c1 - c2) * (c1 - c2) := by
  have hsq : 0 ≤ (c1 - c2) * (c1 - c2) := int_mul_self_nonneg (c1 - c2)
  exact ⟨by grind, by grind⟩
