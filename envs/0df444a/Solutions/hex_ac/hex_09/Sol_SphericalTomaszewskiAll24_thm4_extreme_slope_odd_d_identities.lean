-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm4_extreme_slope_odd_d_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:51:04.707385+00:00
-- url     : https://prove2.me/submissions/195c2969-ce5d-4176-aa1d-7bc3aadf2ba0

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution :
    (1 * 1 * 2 * 6 = 4 * 3 * 1) ∧
    (9 * 4 * 4 * 35 = 16 * 7 * 15 * 3) ∧
    (225 * 16 * 16 * 77 = 256 * 11 * 315 * 5) ∧
    (1225 * 64 * 32 * 1287 = 1024 * 15 * 3003 * 70) ∧
    (1 * 35 > 3 * 6 ∧ 3 * 77 > 5 * 35 ∧ 5 * 1287 > 70 * 77) := by norm_num
