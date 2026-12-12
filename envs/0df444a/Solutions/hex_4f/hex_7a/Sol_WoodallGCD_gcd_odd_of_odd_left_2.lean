-- Prove2me | solution 2 for WoodallGCD.gcd_odd_of_odd_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:47:49.100253+00:00
-- url     : https://prove2.me/submissions/42744fca-3e76-4481-a021-bd6fc77cc62f

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution {a b : Nat} (ha : a % 2 = 1) :
    Nat.gcd a b % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one (Nat.gcd a b) with h | h
  · have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_of_mod_eq_zero h
    have := Nat.dvd_trans h2 (Nat.gcd_dvd_left a b)
    omega
  · exact h
