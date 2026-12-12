-- Prove2me | solution 1 for WignerRenyiHermite.t27_parabola_strict_convexity_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:25:36.523093+00:00
-- url     : https://prove2.me/submissions/5185b948-70ea-4ec9-8531-e5c62388efe2

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (N u v : Int) :
    2 * ((N - 1) * u ^ 2 + (1 - u) ^ 2 + (N - 1) * v ^ 2 + (1 - v) ^ 2)
    - ((N - 1) * (u + v) ^ 2 + (2 - u - v) ^ 2)
    = N * (u - v) ^ 2 := by ring
