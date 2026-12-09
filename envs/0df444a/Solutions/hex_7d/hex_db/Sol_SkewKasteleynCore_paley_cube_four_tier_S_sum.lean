-- Prove2me | solution 1 for SkewKasteleynCore.paley_cube_four_tier_S_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:12:35.087576+00:00
-- url     : https://prove2.me/submissions/34e36600-649b-45f1-83f5-bbd8a3111c7a

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (q r : Nat) (hq : q % 2 = 1) (hr2 : 2 ≤ r) (hr : 2 * r ≤ q + 1) :
    r + ((q + 1) / 2 - r) + ((q + 1) / 2 - r) + (r - 2) + 1 = q := by
  omega
