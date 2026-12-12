-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm61_stanley_sandwich_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:24:05.13682+00:00
-- url     : https://prove2.me/submissions/4c182f6a-189c-4292-9c12-c363a1547e33

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution (S d p_b0a0 p_a1b0 p_mid r0 r1 r2 tail : Int)
    (hpart : p_b0a0 + p_a1b0 + p_mid = S) (hd1 : p_b0a0 ≤ d) (hd2 : p_a1b0 ≤ d)
    (hsum : p_mid ≤ r0 + r1 + tail) (hr : r2 < r1) (htail : (r1 - r2) * tail ≤ r1 * r2) :
    S - 2 * d ≤ p_mid ∧ (S - 2 * d - r0 - r1) * (r1 - r2) ≤ r1 * r2 := by
  have hmid : S - 2 * d ≤ p_mid := by omega
  constructor
  · exact hmid
  · have hle : S - 2 * d - r0 - r1 ≤ tail := by omega
    have hmul : (S - 2 * d - r0 - r1) * (r1 - r2) ≤ tail * (r1 - r2) :=
      Int.mul_le_mul_of_nonneg_right hle (by omega)
    rw [Int.mul_comm tail (r1 - r2)] at hmul
    exact Int.le_trans hmul htail
