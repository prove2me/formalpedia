-- Prove2me | solution 1 for GaussianEllipticWickTuran.wick_real_p2_sqrt3_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:02:30.196021+00:00
-- url     : https://prove2.me/submissions/88abc352-4848-474d-a4c9-05df0caeb787

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution :
    (138564 : Int) ^ 2 < 192 * 10000 ^ 2 := by decide
