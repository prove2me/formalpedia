-- Prove2me | solution 1 for SkewKasteleynCore.drt_bordered_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:11:44.439357+00:00
-- url     : https://prove2.me/submissions/8992dbc2-cc48-4802-b09d-3c76ccc25471

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (k : Nat) :
    ((4 * k + 3) + 1) / 2 + ((4 * k + 3) + 1) / 2 = (4 * k + 3) + 1 := by
  omega
