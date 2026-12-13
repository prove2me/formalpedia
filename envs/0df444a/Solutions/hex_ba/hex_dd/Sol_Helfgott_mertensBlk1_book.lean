-- Prove2me | solution 1 for Helfgott.mertensBlk1_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:53.942864+00:00
-- url     : https://prove2.me/submissions/f2eefda8-e598-4ee4-b755-f36548ca674b

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_d3.hex_bd.Def_RS01
import Definitions.hex_dd.hex_0b.Def_RS03
import Definitions.hex_83.hex_b4.Def_RS05
import Definitions.hex_77.hex_b0.Def_RS07

theorem solution : MoebiusCert.SegGood 262144 100663296 (24) (2048) := by
  have h0 := MoebiusCert.Agg.large_00
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_01) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_02) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_03) (by norm_num) (by norm_num)
  exact h3
