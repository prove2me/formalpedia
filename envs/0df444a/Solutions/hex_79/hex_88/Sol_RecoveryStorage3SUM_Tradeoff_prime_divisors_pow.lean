-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.prime_divisors_pow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:05:33.848764+00:00
-- url     : https://prove2.me/submissions/ac12d3cc-fb06-4118-bc1f-66b53f761ac2

import Mathlib
set_option autoImplicit false
theorem solution (d : ℤ) (hd : d ≠ 0) (S : Finset ℕ) (P : ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ P ≤ q ∧ (q : ℤ) ∣ d) :
    P ^ S.card ≤ d.natAbs := by
  have hdiv : (∏ q ∈ S, q) ∣ d.natAbs := by
    apply Finset.prod_primes_dvd
    · intro a ha; exact (hS a ha).1.prime
    · intro a ha; exact Int.natCast_dvd.mp (hS a ha).2.2
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  calc P ^ S.card ≤ ∏ q ∈ S, q := Finset.pow_card_le_prod S id P (fun q hq => (hS q hq).2.1)
    _ ≤ d.natAbs := Nat.le_of_dvd hpos hdiv
