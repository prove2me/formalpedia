-- Prove2me | solution 1 for SkewKasteleynCore.kast_prism_odd_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:10:25.886884+00:00
-- url     : https://prove2.me/submissions/7547b248-7419-45b6-aa74-e2afa24ed56c

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (n : Nat) (hn : 3 ≤ n) :
    (2 * n - 2) + 2 = 2 * n := by
  omega
