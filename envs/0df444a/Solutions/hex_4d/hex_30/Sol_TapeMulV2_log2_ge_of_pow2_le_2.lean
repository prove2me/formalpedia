-- Prove2me | solution 2 for TapeMulV2.log2_ge_of_pow2_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:00:19.650529+00:00
-- url     : https://prove2.me/submissions/5878e4f6-87c1-4566-a309-00c6cf073ec3

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (k n : Nat) (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  have hn : n ≠ 0 := by
    have : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  exact (Nat.le_log2 hn).mpr h
