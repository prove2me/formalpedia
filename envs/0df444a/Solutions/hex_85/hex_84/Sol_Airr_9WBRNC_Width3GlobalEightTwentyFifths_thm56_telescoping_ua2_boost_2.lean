-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm56_telescoping_ua2_boost
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:22:36.033418+00:00
-- url     : https://prove2.me/submissions/386b0cf1-004b-4dab-a939-bbd37563234c

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC
import Theorems.hex_97.hex_a1.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_thm55_telescoping_uc2_boost

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (x al ua zB q_a1b u_a2 : Int)
    (hcons : ua = zB + q_a1b + u_a2)
    (halx : al ≤ x) (hmtp : al * ua ≤ x * q_a1b) :
    al * (ua * (2 * x - al) - x * zB) ≤ x * (x * q_a1b + al * u_a2) :=
  thm55_telescoping_uc2_boost x al ua zB q_a1b u_a2 hcons halx hmtp
