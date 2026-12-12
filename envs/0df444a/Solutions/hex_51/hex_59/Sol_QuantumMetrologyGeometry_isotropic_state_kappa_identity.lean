-- Prove2me | solution 1 for QuantumMetrologyGeometry.isotropic_state_kappa_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:24:00.931032+00:00
-- url     : https://prove2.me/submissions/2e422e23-5fad-480d-b0ce-c2faee92b38a

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
open QuantumMetrologyGeometry

theorem solution (d a b : Int) :
    let pmax := a * (d - 1) + b
    let pmin := b - a
    (pmax - pmin) * ((d - 2) * a + 2 * b) = (d * a) * (pmax + pmin) := by
  intro _ _; ring
