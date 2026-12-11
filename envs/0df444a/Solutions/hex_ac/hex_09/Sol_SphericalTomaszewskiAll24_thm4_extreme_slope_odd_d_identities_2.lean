-- Prove2me | solution 2 for SphericalTomaszewskiAll24.thm4_extreme_slope_odd_d_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:39:00.295175+00:00
-- url     : https://prove2.me/submissions/cf5ec16e-b8a0-4cc5-a63b-0c0f6b350979

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution :
    (1 * 1 * 2 * 6 = 4 * 3 * 1) ∧
    (9 * 4 * 4 * 35 = 16 * 7 * 15 * 3) ∧
    (225 * 16 * 16 * 77 = 256 * 11 * 315 * 5) ∧
    (1225 * 64 * 32 * 1287 = 1024 * 15 * 3003 * 70) ∧
    (1 * 35 > 3 * 6 ∧ 3 * 77 > 5 * 35 ∧ 5 * 1287 > 70 * 77) := by
  decide
