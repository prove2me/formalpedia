-- Prove2me | solution 2 for QuantumMetrologyGeometry.bloch_ball_separable_holevo_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:29:11.848773+00:00
-- url     : https://prove2.me/submissions/423d07c8-6900-459e-87ef-31a1cead9113

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (a b : Int) (ha : 0 < a) (hab : a < b) :
    9 * (3 * b + 2 * a) < 5 * (9 * b) ∧ 9 * b < 3 * (3 * b + 2 * a) := by
  omega
