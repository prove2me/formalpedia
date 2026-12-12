-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm44_chain_adjacent_swap_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:19:20.437461+00:00
-- url     : https://prove2.me/submissions/a6276a82-ba62-491f-a9ce-8e5a85070ebd

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (S p_pre p_mid p_post d : Int)
    (hsum : p_pre + p_mid + p_post = S)
    (hpre : p_pre ≤ d) (hpost : p_post ≤ d) (hswap : p_mid ≤ p_pre) :
    S ≤ 3 * d := by omega
