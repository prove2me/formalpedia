-- Prove2me | solution 1 for Helfgott.mertensBlk0_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:54.308428+00:00
-- url     : https://prove2.me/submissions/e60f00ed-94b3-4047-ac39-b42278cf8fcd

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_3e.hex_28.Def_MERTSMALL

theorem solution : MoebiusCert.SegGood 1 262143 (0) (24) := MoebiusCert.Agg.small
