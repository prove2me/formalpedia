-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.spinBit_top_hi
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:34:25.360186+00:00
-- url     : https://prove2.me/submissions/c11ee5aa-c84d-40b1-8f27-0249f4968d00

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (k L : Nat) (hk : k < 2 ^ L) : spinBit (k + 2 ^ L) L = -1 := by
  unfold spinBit
  have hpos : 0 < 2 ^ L := Nat.pow_pos (by omega)
  have : (k + 2 ^ L) / 2 ^ L = 1 := by
    have h1 : k + 2 ^ L = k + 1 * 2 ^ L := by omega
    rw [h1, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hk]
  rw [this]; rfl
