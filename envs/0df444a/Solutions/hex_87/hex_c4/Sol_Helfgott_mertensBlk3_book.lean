-- Prove2me | solution 1 for Helfgott.mertensBlk3_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:54.056687+00:00
-- url     : https://prove2.me/submissions/93ca52cb-c299-4f38-9553-00bf477c1d40

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_ac.hex_20.Def_RS16
import Definitions.hex_ed.hex_2b.Def_RS18
import Definitions.hex_40.hex_64.Def_RS20
import Definitions.hex_95.hex_68.Def_RS22

theorem solution : MoebiusCert.SegGood 201588736 100663296 (-188) (-2888) := by
  have h0 := MoebiusCert.Agg.large_08
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_09) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_10) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_11) (by norm_num) (by norm_num)
  exact h3
