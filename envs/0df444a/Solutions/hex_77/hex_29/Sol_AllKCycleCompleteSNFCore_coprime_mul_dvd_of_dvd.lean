-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.coprime_mul_dvd_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:54:06.127883+00:00
-- url     : https://prove2.me/submissions/e4c0247d-e606-4f96-bd1e-ed0bf78c0f7d

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem solution {a b n : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  have h1 : a * b ∣ n * b := Nat.mul_dvd_mul_right ha b
  have h2 : a * b ∣ n * a := by rw [Nat.mul_comm n a]; exact Nat.mul_dvd_mul_left a hb
  have hg : a * b ∣ Nat.gcd (n * a) (n * b) := Nat.dvd_gcd h2 h1
  rw [Nat.gcd_mul_left n a b, hcop, Nat.mul_one] at hg
  exact hg
