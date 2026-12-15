-- Prove2me | solution 1 for BoundedPrimeGap.zhang3pow4omega_le
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T14:08:20.132788+00:00
-- url     : https://prove2.me/submissions/99039214-11ac-4dee-800a-b5f677805924

import Mathlib

theorem solution (q : ℕ) (hq : 2 ≤ q) :
    (3:ℝ) ^ ((q.primeFactors.card : ℝ) / 4) ≤ (q:ℝ) ^ ((1:ℝ) / 2) := by
  have hprod : 2 ^ q.primeFactors.card ≤ q := by
    calc
      _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hcast : (2 : ℝ) ^ q.primeFactors.card ≤ q := by exact_mod_cast hprod
  have hpow : (3 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) ^ 2 := by
    calc
      _ ≤ ((2 : ℝ) ^ 2) ^ q.primeFactors.card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((2 : ℝ) ^ q.primeFactors.card) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hcast _
  by_contra! h
  have h4 := pow_lt_pow_left₀ h (by positivity) (show (4 : ℕ) ≠ 0 by decide)
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity),
      show (1:ℝ) / 2 * ↑(4:ℕ) = ↑(2:ℕ) by norm_num,
      show (q.primeFactors.card:ℝ) / 4 * ↑(4:ℕ) = q.primeFactors.card by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast] at h4
  exact hpow.not_gt h4
