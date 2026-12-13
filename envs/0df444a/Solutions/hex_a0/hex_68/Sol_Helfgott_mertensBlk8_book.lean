-- Prove2me | solution 1 for Helfgott.mertensBlk8_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:21:07.508316+00:00
-- url     : https://prove2.me/submissions/c1979d71-ad04-4fa7-b7dd-18c3beb016e0

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_08.hex_91.Def_ZRS54_N
import Definitions.hex_75.hex_5c.Def_ZRS56_N
import Definitions.hex_fe.hex_01.Def_ZRS58_N
import Definitions.hex_32.hex_04.Def_ZRS60_N

theorem solution : MoebiusCert.SegGood 704905216 100663296 (-7034) (333) := by
  have h0 := MoebiusCert.Agg.large_28
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_29) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_30) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_31) (by norm_num) (by norm_num)
  exact h3
