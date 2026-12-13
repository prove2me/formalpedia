-- Prove2me | solution 1 for Helfgott.mertensBlk4_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:21:03.15287+00:00
-- url     : https://prove2.me/submissions/bc66dff8-6488-4997-bf86-0e24db16bfe2

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_19.hex_bc.Def_RS24
import Definitions.hex_78.hex_6c.Def_ZRS25_N
import Definitions.hex_54.hex_73.Def_ZRS27_N
import Definitions.hex_a2.hex_c7.Def_ZRS29_N

theorem solution : MoebiusCert.SegGood 302252032 100663296 (-2888) (-822) := by
  have h0 := MoebiusCert.Agg.large_12
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_13) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_14) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_15) (by norm_num) (by norm_num)
  exact h3
