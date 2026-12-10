-- Prove2me | solution 1 for GaussianEllipticWickTuran.rank_k_staircase_strict_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:05:01.002557+00:00
-- url     : https://prove2.me/submissions/4ab87516-4311-4289-96d3-b7c7fe294de2

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    (1 : Int) * 10000 < 2 * 5236 ∧
    52360 < 52448 ∧
    52448 < 53370 ∧
    5337 < 5870 ∧
    5870 < 5996 ∧
    5996 * 5 < 3 * 10000 ∧
    3 * 10000 < 5 * 6212 ∧
    6212 < 6268 ∧
    6268 * 25 < 16 * 10000 ∧
    16 * 10000 < 25 * 6494 ∧
    6494 < 6541 ∧
    6541 < 6623 ∧
    6623 * 3 < 2 * 10000 ∧
    2 * 1000000 < 3 * 666885 := by decide
