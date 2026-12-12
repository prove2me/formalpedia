-- Prove2me | solution 2 for WignerRenyiHermite.t32_ccz_cccz_collapse_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:32:21.364501+00:00
-- url     : https://prove2.me/submissions/e7819cbb-50e3-47c3-83b9-6dd779d36afa

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution :
    (35 : Int) * 35 * 35 * 35 > 6 * 63 * 63 * 63 ∧
    (195 : Int) * 195 * 195 * 195 > 87 * 255 * 255 * 255 := by
  decide
