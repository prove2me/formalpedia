-- Prove2me | solution 2 for RechtReComplete45.c4_exact_n4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:56:17.739497+00:00
-- url     : https://prove2.me/submissions/a0cc9cad-d9a5-46a8-b22c-126cdc0ed151

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution : c4Num 4 * 2187 = 2048 * c4Den 4 := by decide
