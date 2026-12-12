-- Prove2me | solution 2 for OV82.prime_dvd_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:45:56.015084+00:00
-- url     : https://prove2.me/submissions/bb927289-0896-4661-9d94-011c401e61e5

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hgcd_one : Nat.gcd p a = 1 := by
      rcases hp.2 _ hgcd_dvd with h1 | hp'
      · exact h1
      · have : p ∣ a := hp' ▸ Nat.gcd_dvd_right p a
        exact absurd this ha
    have hmul_gcd : Nat.gcd (p * b) (a * b) = b := by
      rw [Nat.gcd_mul_right, hgcd_one, Nat.one_mul]
    have h1 : p ∣ p * b := Nat.dvd_mul_right p b
    have h2 : p ∣ Nat.gcd (p * b) (a * b) := Nat.dvd_gcd h1 hdvd
    rw [hmul_gcd] at h2
    exact h2
