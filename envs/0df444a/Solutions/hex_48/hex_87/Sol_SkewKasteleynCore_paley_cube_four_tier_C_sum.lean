-- Prove2me | solution 1 for SkewKasteleynCore.paley_cube_four_tier_C_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:12:18.297924+00:00
-- url     : https://prove2.me/submissions/fc63bf20-890c-4d97-b2fd-8d7e32be6d1c

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (q r : Nat) (hq : q % 2 = 1) (hr : 2 * r ≤ q + 1) :
    r + ((q + 1) / 2 - r) + ((q + 1) / 2 - r) + r = q + 1 := by
  omega
