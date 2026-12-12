-- Prove2me | solution 1 for QuantumMetrologyGeometry.mixed_full_tomography_advantage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:24:08.563231+00:00
-- url     : https://prove2.me/submissions/f162ab89-def6-4e95-ad4f-84419b4850c6

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
open QuantumMetrologyGeometry

theorem solution (d : Int) :
    let p := d * d - 1
    p * p = (d - 1) * ((d + 1) * p) := by intro p; simp only [p]; ring
