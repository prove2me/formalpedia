-- Prove2me | solution 1 for BoundedPrimeGap.pi_70m_sub_pi_3_5m_gt
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T16:32:55.741195+00:00
-- url     : https://prove2.me/submissions/0ad989c0-3ca1-42ee-9ef5-75174addcff7

import Mathlib
import Theorems.hex_9d.hex_16.Thm_TaoFivePrimes_rosser_schoenfeld_theta_lower_finite_large_high

open Finset Real

private theorem theta_interval (a b : ℕ) (hab : a ≤ b) :
    Chebyshev.theta b - Chebyshev.theta a ≤
      ((Nat.primeCounting b - Nat.primeCounting a : ℕ) : ℝ) * log b := by
  have hsub : a.primesLE ⊆ b.primesLE := Nat.primesLE_mono hab
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    ← card_sdiff_of_subset hsub]
  have hsum := sum_sdiff hsub (f := fun p : ℕ => log p)
  calc
    _ = ∑ p ∈ b.primesLE \ a.primesLE, log p := by linarith only [hsum]
    _ ≤ ∑ _p ∈ b.primesLE \ a.primesLE, log b := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp_le, hp_prime⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
      exact log_le_log (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hp_le)
    _ = _ := by simp

theorem solution :
    3500000 < Nat.primeCounting 70000000 - Nat.primeCounting 3500000 := by
  have hlarge := TaoFivePrimes.rosser_schoenfeld_theta_lower_finite_large_high
    70000000 (by norm_num) (by norm_num)
  have hsqrt : sqrt 70000000 ≤ (8400 : ℝ) := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hsmall := Chebyshev.theta_le_log4_mul_x (x := 3500000) (by norm_num)
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at hsmall
  have hl := Real.log_le_log (by norm_num : 0 < (70000000 : ℝ)^2)
    (by norm_num : (70000000 : ℝ)^2 ≤ 2^53)
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl hsmall
  have hlog : log 70000000 ≤ 18.55 := by linarith only [hl, Real.log_two_lt_d9]
  have hdiff := theta_interval 3500000 70000000 (by decide)
  push_cast only [Nat.cast_ofNat] at hdiff
  by_contra! h
  have hcount : ((Nat.primeCounting 70000000 - Nat.primeCounting 3500000 : ℕ) : ℝ) ≤ 3500000 := by
    exact_mod_cast h
  have hweight := mul_le_mul hcount hlog (log_nonneg (by norm_num)) (by norm_num)
  linarith only [hweight, hdiff, hlarge, hsqrt, hsmall, Real.log_two_lt_d9]
