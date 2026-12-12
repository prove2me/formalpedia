-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.spinBit_top_hi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:31:02.735818+00:00
-- url     : https://prove2.me/submissions/3c596b32-bf07-495c-9c16-d46bab22501b

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem solution (k L : Nat) (hk : k < 2 ^ L) : spinBit (k + 2 ^ L) L = -1 := by
  unfold spinBit
  have : (k + 2 ^ L) / 2 ^ L = 1 := by
    rw [Nat.add_div_right _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hk]
  rw [this]; simp

