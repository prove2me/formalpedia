-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm61_stanley_sandwich_partition
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:04:32.934727+00:00
-- url     : https://prove2.me/submissions/ca19d3ae-802a-4760-988f-7fb2f551f426

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q
theorem solution (S d p_b0a0 p_a1b0 p_mid r0 r1 r2 tail : Int)
    (hpart : p_b0a0 + p_a1b0 + p_mid = S) (hd1 : p_b0a0 ≤ d) (hd2 : p_a1b0 ≤ d)
    (hsum : p_mid ≤ r0 + r1 + tail) (hr : r2 < r1) (htail : (r1 - r2) * tail ≤ r1 * r2) :
    S - 2 * d ≤ p_mid ∧ (S - 2 * d - r0 - r1) * (r1 - r2) ≤ r1 * r2 := by
  refine ⟨by omega, ?_⟩
  have h := Int.mul_le_mul_of_nonneg_right (show S - 2 * d - r0 - r1 ≤ tail by omega) (show 0 ≤ r1 - r2 by omega)
  grind
