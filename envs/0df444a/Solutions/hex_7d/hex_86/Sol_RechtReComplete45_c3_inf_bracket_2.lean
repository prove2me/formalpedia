-- Prove2me | solution 2 for RechtReComplete45.c3_inf_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:30:17.540129+00:00
-- url     : https://prove2.me/submissions/58fc32a5-be52-4cde-a568-2501853482ed

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution :
    ((864 : Int) * (16 * 16) - 136 * (16 * 100) - (100 * 100) < 0) ∧
    ((864 : Int) * (17 * 17) - 136 * (17 * 100) - (100 * 100) > 0) := by decide
