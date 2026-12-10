-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_quaternionic_p1_p2_p3_p4_normalized
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:01:40.143408+00:00
-- url     : https://prove2.me/submissions/dc8d3a9f-c9e2-445c-aa41-f24cbd6cb41f

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    (2 + 1 : Int) = 3 ∧
    (3 + 6 + 1 : Int) = 10 ∧
    (4 + 18 + 12 + 1 : Int) = 35 ∧
    (5 + 40 + 60 + 20 + 1 : Int) = 126 := by decide
