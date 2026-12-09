-- Prove2me | solution 1 for SkewKasteleynCore.kast_prism_mod4_2_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:10:59.223834+00:00
-- url     : https://prove2.me/submissions/acbea6a5-ae92-4535-8831-13123668738f

import Definitions.hex_7b.hex_b9.Def_SkewKasteleynSNFCore_8VCTZ2

open SkewKasteleynCore

theorem solution (r : Nat) :
    (8 * r) + 2 + 2 = 2 * (4 * r + 2) := by
  omega
