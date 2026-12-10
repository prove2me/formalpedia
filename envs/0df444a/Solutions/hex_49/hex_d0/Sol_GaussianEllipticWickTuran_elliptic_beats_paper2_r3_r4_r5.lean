-- Prove2me | solution 1 for GaussianEllipticWickTuran.elliptic_beats_paper2_r3_r4_r5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:59:47.512329+00:00
-- url     : https://prove2.me/submissions/31fff4a0-40d0-46a4-bc13-ee8d1696630e

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    (7015 : Int) < 7273 ∧ (7792 : Int) < 8361 ∧ (8248 : Int) < 9111 := by decide
