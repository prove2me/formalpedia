-- Prove2me | solution 1 for OpenAISunflowersSharpExt.prime_coprime_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:09:09.442919+00:00
-- url     : https://prove2.me/submissions/28724290-481f-47ed-9edc-659b0abe4d18

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (p j : Nat) (hp : IsPrime p) (hj1 : 1 ≤ j) (hjp : j < p) :
    Nat.gcd p j = 1 := by
  have hdvd_p : Nat.gcd p j ∣ p := Nat.gcd_dvd_left p j
  have hdvd_j : Nat.gcd p j ∣ j := Nat.gcd_dvd_right p j
  rcases hp.2 (Nat.gcd p j) hdvd_p with h1 | hp_eq
  · exact h1
  · rw [hp_eq] at hdvd_j
    have hle : p ≤ j := Nat.le_of_dvd (by omega) hdvd_j
    omega
