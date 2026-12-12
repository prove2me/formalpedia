-- Prove2me | solution 1 for QuantumMetrologyGeometry.bloch_ball_separable_holevo_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:24:11.122188+00:00
-- url     : https://prove2.me/submissions/cfe46f4a-401d-43f4-a479-b2407de5144d

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
open QuantumMetrologyGeometry

theorem solution (a b : Int) (ha : 0 < a) (hab : a < b) :
    9 * (3 * b + 2 * a) < 5 * (9 * b) ∧ 9 * b < 3 * (3 * b + 2 * a) := by omega
