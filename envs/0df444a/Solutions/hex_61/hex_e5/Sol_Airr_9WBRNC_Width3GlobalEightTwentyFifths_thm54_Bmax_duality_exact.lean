-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm54_Bmax_duality_exact
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:04:30.984051+00:00
-- url     : https://prove2.me/submissions/9bddab0d-55d3-4bb1-936a-490696261db7

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution (x al ua zB q_a1b u_a2 : Int)
    (hx : 0 ≤ x) (hcons : ua = zB + q_a1b + u_a2)
    (hu2 : 0 ≤ u_a2) (hmtp : al * ua ≤ x * q_a1b) :
    x * zB ≤ ua * (x - al) := by
  subst hcons
  have h1 : 0 ≤ x * u_a2 := Int.mul_nonneg hx hu2
  grind
