-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.extended_golay_odd_krawtchouk_tightness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:11:08.174472+00:00
-- url     : https://prove2.me/submissions/65e8088d-5587-427e-a3c2-be80127690bc

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution :
    sumBinom 23 3 = 2048 ∧
    2 * sumBinom 23 3 = 4096 ∧
    sumBinom 24 3 = 2325 ∧
    binom 23 3 = 1771 ∧
    4096 = 2325 + 1771 ∧
    sumBinom 24 4 = 12951 ∧
    binom 23 4 = 8855 ∧
    12951 = 4096 + 8855 := by
  decide +kernel
