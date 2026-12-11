-- Prove2me | solution 1 for RechtReComplete45.c3_inf_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:57:02.784931+00:00
-- url     : https://prove2.me/submissions/b5888b31-ab8f-4ab1-befd-c986cc340482

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
open RechtReComplete45

theorem solution : ((864 : Int) * (16 * 16) - 136 * (16 * 100) - (100 * 100) < 0) ∧     ((864 : Int) * (17 * 17) - 136 * (17 * 100) - (100 * 100) > 0) := by decide
