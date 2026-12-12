-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm54_Bmax_duality_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:22:08.253372+00:00
-- url     : https://prove2.me/submissions/f7e1b5ab-9eff-47ea-9b77-146b3aa40f11

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (x al ua zB q_a1b u_a2 : Int)
    (hx : 0 ≤ x) (hcons : ua = zB + q_a1b + u_a2)
    (hu2 : 0 ≤ u_a2) (hmtp : al * ua ≤ x * q_a1b) :
    x * zB ≤ ua * (x - al) := by
  have h1 : x * ua = x * zB + x * q_a1b + x * u_a2 := by
    rw [hcons, Int.mul_add, Int.mul_add]
  have h2 : 0 ≤ x * u_a2 := Int.mul_nonneg hx hu2
  have h3 : ua * (x - al) = x * ua - al * ua := by
    rw [Int.mul_sub, Int.mul_comm ua x, Int.mul_comm ua al]
  rw [h3]; omega
