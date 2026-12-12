-- Prove2me | solution 3 for LefebvreLemmas.nt_factorial_not_isSquare
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T00:54:46.774309+00:00
-- url     : https://prove2.me/submissions/4cbd5356-9bb2-4ab2-b70a-4edf3beaf045

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 2 ≤ n) : ¬ IsSquare n.factorial := by
  rintro ⟨r, hr⟩
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := by omega
  have hn2 : n < 2 * p := by omega
  have hpd : p ∣ n.factorial := hp.dvd_factorial.2 hpn
  rw [hr] at hpd
  have hpr : p ∣ r := (hp.dvd_mul.1 hpd).elim id id
  have h2 : p ^ 2 ∣ n.factorial := by rw [hr, pow_two]; exact mul_dvd_mul hpr hpr
  have hlog : Nat.log p n < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have := hp.two_le
    nlinarith
  rw [hp.pow_dvd_factorial_iff hlog] at h2
  simp at h2
  have : n / p = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  omega
