-- Prove2me | solution 1 for Conway99Terwilliger.six_orbit_orthogonality_P_rows
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:20:07.718889+00:00
-- url     : https://prove2.me/submissions/c29376b6-feb1-4cd3-b224-c0103fb563a2

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    -- Eigenvalues of O_0..O_5 on [1, 35, 14, 21, 6, 7] satisfy weighted sum = 0
    (1 : Int) * 1 + 35 * 1 + 14 * 1 + 21 * 1 + 6 * 1 + 7 * 1 = 84 ∧
    (1 : Int) * 2 + 35 * 0 + 14 * 2 + 21 * (-2) + 6 * 2 + 7 * 0 = 0 ∧
    (1 : Int) * 1 + 35 * (-1) + 14 * 1 + 21 * 1 + 6 * 1 + 7 * (-1) = 0 ∧
    (1 : Int) * 20 + 35 * (-2) + 14 * (-4) + 21 * 0 + 6 * 6 + 7 * 10 = 0 ∧
    (1 : Int) * 20 + 35 * 2 + 14 * (-4) + 21 * 0 + 6 * 6 + 7 * (-10) = 0 ∧
    (1 : Int) * 40 + 35 * 0 + 14 * 4 + 21 * 0 + 6 * (-16) + 7 * 0 = 0 := by decide
