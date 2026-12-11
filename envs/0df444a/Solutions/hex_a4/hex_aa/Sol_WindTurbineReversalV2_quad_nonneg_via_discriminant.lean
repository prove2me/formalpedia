-- Prove2me | solution 1 for WindTurbineReversalV2.quad_nonneg_via_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:10:19.120633+00:00
-- url     : https://prove2.me/submissions/37bd7034-4114-4e12-bb3c-e34315e4d4b3

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Mathlib.Tactic

open WindTurbineReversalV2

theorem solution (A B C v : Int) (hA : 0 < A) (hdisc : 0 ≤ 4 * A * C - B * B) :
    0 ≤ A * v * v + B * v + C := by
  have h : 0 ≤ 4 * A * (A * v * v + B * v + C) := by nlinarith [sq_nonneg (2 * A * v + B)]
  by_contra hn
  push_neg at hn
  nlinarith
