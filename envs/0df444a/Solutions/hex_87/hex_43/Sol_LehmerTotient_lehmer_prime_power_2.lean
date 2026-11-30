-- Prove2me | solution 2 for LehmerTotient.lehmer_prime_power
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-11-28T01:48:27.960859+00:00
-- url     : https://prove2.me/submissions/5bf57b23-5f08-4640-ab6e-04be00ebe708

import Mathlib

set_option autoImplicit false


/-- Lehmer's totient problem for prime powers: `φ(p^k) = p^(k-1)(p-1)` is divisible by `p`
as soon as `k ≥ 2`, while `p ∣ p^k - 1` is impossible. -/
theorem solution {n : Nat} (hn : 1 < n) (hp : IsPrimePow n)
    (h : Nat.totient n ∣ n - 1) : Nat.Prime n := by
  obtain ⟨p, k, hpp, hk, rfl⟩ := hp
  have hp' : Nat.Prime p := hpp.nat_prime
  by_cases hk1 : k = 1
  · subst hk1; simpa using hp'
  · exfalso
    have hk2 : 2 ≤ k := by omega
    have h1 : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp' hk
    have hpd : p ∣ Nat.totient (p ^ k) := by
      rw [h1]
      exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
    have h2 : p ∣ p ^ k - 1 := hpd.trans h
    have h3 : p ∣ p ^ k := dvd_pow_self p (by omega)
    have h4 : p ∣ p ^ k - (p ^ k - 1) := Nat.dvd_sub h3 h2
    have h5 : p ^ k - (p ^ k - 1) = 1 := by
      have : 0 < p ^ k := pow_pos hp'.pos k
      omega
    rw [h5] at h4
    exact hp'.one_lt.ne' (Nat.dvd_one.mp h4)
