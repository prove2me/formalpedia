-- Prove2me | solution 1 for SkewKasteleynCore.drt_sf_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:11:32.679901+00:00
-- url     : https://prove2.me/submissions/ec79f318-73fb-4542-a206-2386b4d684a2

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (k : Nat) :
    ((4 * k + 3) + 1) / 2 + ((4 * k + 3) - 3) / 2 + 1 = 4 * k + 3 := by
  omega
