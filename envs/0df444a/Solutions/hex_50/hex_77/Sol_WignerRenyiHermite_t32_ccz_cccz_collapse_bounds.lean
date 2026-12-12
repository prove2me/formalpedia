-- Prove2me | solution 1 for WignerRenyiHermite.t32_ccz_cccz_collapse_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:24:17.345327+00:00
-- url     : https://prove2.me/submissions/eb1006bc-261c-4490-8252-8449dfbd6b99

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution :
    (35 : Int) * 35 * 35 * 35 > 6 * 63 * 63 * 63 ∧
    (195 : Int) * 195 * 195 * 195 > 87 * 255 * 255 * 255 := by decide
