-- Prove2me | solution 1 for RechtReComplete45.c4_exact_n4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:54:56.12779+00:00
-- url     : https://prove2.me/submissions/180f15c1-97e3-477c-ad07-636858ee440a

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution : c4Num 4 * 2187 = 2048 * c4Den 4 := by
  decide
