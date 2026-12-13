-- Prove2me | solution 1 for Helfgott.mertensBlk10_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:21:11.166906+00:00
-- url     : https://prove2.me/submissions/845297d9-df31-4acb-a1fd-d621b2d06a9c

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_59.hex_95.Def_ZRS69_N
import Definitions.hex_9c.hex_05.Def_ZRS71_N
import Definitions.hex_bb.hex_0f.Def_ZRS73_N
import Definitions.hex_89.hex_ea.Def_ZRS74_N

theorem solution : MoebiusCert.SegGood 906231808 93782016 (9172) (-146) := by
  have h0 := MoebiusCert.Agg.large_36
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_37) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_38) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 93782016) h2 (MoebiusCert.Agg.large_39) (by norm_num) (by norm_num)
  exact h3
