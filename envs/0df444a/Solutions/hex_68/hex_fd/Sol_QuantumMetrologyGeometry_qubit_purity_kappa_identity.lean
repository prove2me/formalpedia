-- Prove2me | solution 1 for QuantumMetrologyGeometry.qubit_purity_kappa_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:24:06.058853+00:00
-- url     : https://prove2.me/submissions/600371f2-7999-439a-8404-e685ef02fbb5

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q
open QuantumMetrologyGeometry

theorem solution (pmax pmin : Int) :
    2 * (pmax * pmax + pmin * pmin) - (pmax + pmin) * (pmax + pmin) =
    (pmax - pmin) * (pmax - pmin) := by ring
