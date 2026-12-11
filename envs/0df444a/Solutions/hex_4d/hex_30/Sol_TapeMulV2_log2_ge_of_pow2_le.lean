-- Prove2me | solution 1 for TapeMulV2.log2_ge_of_pow2_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:39.356822+00:00
-- url     : https://prove2.me/submissions/77143f81-d251-488e-be39-29630129fdc0

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Mathlib.Tactic

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem aux_log (k n : Nat) (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by norm_num) h

theorem solution (k n : Nat) (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by 
  exact aux_log k n h
