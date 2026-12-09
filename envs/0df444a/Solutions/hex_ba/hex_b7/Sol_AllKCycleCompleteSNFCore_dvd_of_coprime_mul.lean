-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.dvd_of_coprime_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:54:39.055741+00:00
-- url     : https://prove2.me/submissions/e06e6a39-0b85-42ad-909f-8e07e9d0a6f7

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem solution {d a b : Nat} (hcop : Nat.gcd d a = 1) (hdvd : d ∣ a * b) : d ∣ b := by
  have h1 : d ∣ b * d := Nat.dvd_mul_left d b
  have h2 : d ∣ b * a := by rw [Nat.mul_comm b a]; exact hdvd
  have hg : d ∣ Nat.gcd (b * d) (b * a) := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left b d a, hcop, Nat.mul_one] at hg
  exact hg
