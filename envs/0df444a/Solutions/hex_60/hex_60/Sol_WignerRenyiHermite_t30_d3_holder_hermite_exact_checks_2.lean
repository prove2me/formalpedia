-- Prove2me | solution 2 for WignerRenyiHermite.t30_d3_holder_hermite_exact_checks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:31:52.531335+00:00
-- url     : https://prove2.me/submissions/67d18415-977b-4da3-a9ac-51e25bb7325a

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution :
    (1 : Int) * 1 * (1 + 8) = 9 ∧
    (13 : Int) * 13 * 49 ≥ 9 * 9 * 9 * 9 ∧
    (9 : Int) * 16 * 72 ≤ 68 * 68 * 32 ∧
    (7 : Int) * 7 * 15 ≥ 9 * 9 * 4 ∧
    (9 : Int) * 16 * 32 ≤ 20 * 20 * 21 := by
  decide
