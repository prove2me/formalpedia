-- Prove2me | solution 1 for Helfgott.mertensBlk6_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T08:21:03.112388+00:00
-- url     : https://prove2.me/submissions/cb107032-dd51-4472-9e24-b124610b7bc8

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_ff.hex_2a.Def_RS42
import Definitions.hex_bc.hex_c7.Def_RS44
import Definitions.hex_54.hex_77.Def_ZRS39_N
import Definitions.hex_fd.hex_27.Def_ZRS40_N

theorem solution : MoebiusCert.SegGood 503578624 100663296 (-478) (-3723) := by
  have h0 := MoebiusCert.Agg.large_20
  have h1 := MoebiusCert.SegGood.trans_eq (T := 50331648) h0 (MoebiusCert.Agg.large_21) (by norm_num) (by norm_num)
  have h2 := MoebiusCert.SegGood.trans_eq (T := 75497472) h1 (MoebiusCert.Agg.large_22) (by norm_num) (by norm_num)
  have h3 := MoebiusCert.SegGood.trans_eq (T := 100663296) h2 (MoebiusCert.Agg.large_23) (by norm_num) (by norm_num)
  exact h3
