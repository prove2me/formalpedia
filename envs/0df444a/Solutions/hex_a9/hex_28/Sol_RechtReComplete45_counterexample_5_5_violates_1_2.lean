-- Prove2me | solution 2 for RechtReComplete45.counterexample_5_5_violates_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:28:53.541652+00:00
-- url     : https://prove2.me/submissions/b8847329-7279-4ab0-b317-bf524811663c

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution :
    f55Num 23 80 < -f55Den 80 := by decide
