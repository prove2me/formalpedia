-- Prove2me | solution 1 for WignerRenyiHermite.t30_d3_holder_hermite_exact_checks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:23:55.499819+00:00
-- url     : https://prove2.me/submissions/24b79fdf-783c-4b72-aa6d-8c3ebfc2f50f

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution :
    (1 : Int) * 1 * (1 + 8) = 9 ∧
    (13 : Int) * 13 * 49 ≥ 9 * 9 * 9 * 9 ∧
    (9 : Int) * 16 * 72 ≤ 68 * 68 * 32 ∧
    (7 : Int) * 7 * 15 ≥ 9 * 9 * 4 ∧
    (9 : Int) * 16 * 32 ≤ 20 * 20 * 21 := by decide
