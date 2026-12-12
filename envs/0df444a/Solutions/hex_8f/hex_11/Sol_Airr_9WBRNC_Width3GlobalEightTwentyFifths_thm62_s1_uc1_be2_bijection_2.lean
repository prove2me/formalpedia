-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm62_s1_uc1_be2_bijection
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:24:16.417889+00:00
-- url     : https://prove2.me/submissions/4775ddc0-aba5-49cc-b0d7-db29e461d7d2

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (uc uc1 q_c1b uc2 be2 : Int)
    (hcons : uc = uc1 + q_c1b + uc2) (hu2 : 0 ≤ uc2) (hbij : be2 ≤ q_c1b) :
    uc1 + be2 ≤ uc := by
  omega
