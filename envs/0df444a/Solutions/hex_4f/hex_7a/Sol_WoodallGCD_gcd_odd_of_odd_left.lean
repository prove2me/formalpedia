-- Prove2me | solution 1 for WoodallGCD.gcd_odd_of_odd_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:47:39.225389+00:00
-- url     : https://prove2.me/submissions/4c7f86f9-ca81-46ea-b85e-cfecc74f3c36

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution {a b : Nat} (ha : a % 2 = 1) :
    Nat.gcd a b % 2 = 1 := by
  have hdvd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  match h : Nat.gcd a b % 2 with
  | 0 =>
    have h2a : 2 ∣ a := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hdvd
    have hmod : a % 2 = 0 := Nat.mod_eq_zero_of_dvd h2a
    omega
  | 1 => rfl
  | _ + 2 => omega
