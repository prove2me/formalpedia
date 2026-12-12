-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm44_chain_adjacent_swap_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:45:51.327253+00:00
-- url     : https://prove2.me/submissions/9a1d4338-2871-4cec-b42e-361dcfbb76e0

import Mathlib
theorem solution (S p_pre p_mid p_post d : Int)
    (hsum : p_pre + p_mid + p_post = S)
    (hpre : p_pre ≤ d) (hpost : p_post ≤ d) (hswap : p_mid ≤ p_pre) :
    S ≤ 3 * d := by omega
