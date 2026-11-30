-- Prove2me | solution 1 for LehmerTotient.lehmer_prime_power
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T12:59:50.030909+00:00
-- url     : https://prove2.me/submissions/9de14ba5-c190-4df3-8340-89b2e46fa0f9

import Mathlib

theorem solution {n : Nat} (hn : 1 < n) (hp : IsPrimePow n)
    (h : Nat.totient n ∣ n - 1) : Nat.Prime n := by
  obtain ⟨p, e, hprime, he, rfl⟩ := (isPrimePow_nat_iff n).mp hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  cases k with
  | zero => simpa only [pow_one] using hprime
  | succ k =>
    have htot : p ∣ Nat.totient (p ^ (k + 2)) := by
      rw [Nat.totient_prime_pow_succ hprime (k + 1)]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) _
    have hpow : p ∣ p ^ (k + 2) := dvd_pow_self p (Nat.succ_ne_zero _)
    have hone : p ∣ 1 := (Nat.dvd_sub_iff_right hn.le hpow).mp (htot.trans h)
    exact (hprime.not_dvd_one hone).elim
