-- Prove2me | solution 1 for QuantumMetrologyGeometry.depolarizing_no_ancilla_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:27:39.558729+00:00
-- url     : https://prove2.me/submissions/6f05137b-acab-482d-a826-52fe798dc8af

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (c1 c2 : Int) :
    4 * c1 * c2 ≤ (c1 + c2) * (c1 + c2) ∧
    (c1 + c2) * (c1 + c2) - 4 * c1 * c2 = (c1 - c2) * (c1 - c2) := by
  exact ⟨by nlinarith [mul_self_nonneg (c1 - c2)], by ring⟩
