-- Prove2me | solution 1 for DegenerateFlexibleColoring.T14_weighted_averaging_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:49:34.468745+00:00
-- url     : https://prove2.me/submissions/20dede24-4739-4391-8305-f903297b3985

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (m W s_max : Nat) (h : W ≤ m * s_max) (hm : 1 ≤ m) :
    W / m ≤ s_max := by
  have hdiv : m * (W / m) + W % m = W := Nat.div_add_mod W m
  cases Nat.decLe (W / m) s_max with
  | isTrue hle => exact hle
  | isFalse hgt =>
    have hge : s_max + 1 ≤ W / m := by omega
    have hmul : m * (s_max + 1) ≤ m * (W / m) := Nat.mul_le_mul_left m hge
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
