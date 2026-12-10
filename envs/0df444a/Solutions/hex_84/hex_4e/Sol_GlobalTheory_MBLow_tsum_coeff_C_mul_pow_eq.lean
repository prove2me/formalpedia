-- Prove2me | solution 1 for GlobalTheory.MBLow.tsum_coeff_C_mul_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:35:19.530036+00:00
-- url     : https://prove2.me/submissions/098383e1-7e98-46cd-b249-1826e163a632

import Mathlib

theorem solution {K : Type} [NormedField K] (a u : K) :
    ∑' n, PowerSeries.coeff n (PowerSeries.C a) * u ^ n = a := by
  have : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.C a) * u ^ n = if n = 0 then a else 0 := by
    intro n
    rw [PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · simp [h.ne']
  simp_rw [this]
  rw [tsum_eq_single 0 (by intro n hn; simp [hn])]
  simp
