-- Prove2me | solution 1 for ElliottHalberstam.le_totient_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:15:23.504613+00:00
-- url     : https://prove2.me/submissions/ef459fb0-e31b-456c-978c-6d6c490e8b11

import Mathlib
import Theorems.hex_48.hex_0b.Thm_ElliottHalberstam_inv_card_add_one_le_prod

open Finset
open ElliottHalberstam
theorem solution (q : ℕ) : q ≤ q.totient * (Nat.log 2 q + 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hω : #q.primeFactors ≤ Nat.log 2 q := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    calc 2 ^ #q.primeFactors ≤ ∏ p ∈ q.primeFactors, p :=
          pow_card_le_prod _ _ _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hprod := inv_card_add_one_le_prod q.primeFactors
    fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have htot : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := Nat.totient_eq_mul_prod_factors q
    have h2 : ((q.totient : ℚ) : ℝ) = ((q * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [this]
    push_cast at h2
    exact h2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hR : (q : ℝ) ≤ (q.totient : ℝ) * ((Nat.log 2 q : ℝ) + 1) := by
    rw [htot]
    have hc : ((#q.primeFactors : ℝ) + 1) ≤ (Nat.log 2 q : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hω
    have hpos : (0 : ℝ) < (#q.primeFactors : ℝ) + 1 := by positivity
    calc (q : ℝ) = q * (((#q.primeFactors : ℝ) + 1)⁻¹ * ((#q.primeFactors : ℝ) + 1)) := by
          field_simp
      _ ≤ q * ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) * ((Nat.log 2 q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hprod hc hpos.le
            (le_trans (by positivity) hprod)) hqR.le
      _ = _ := by ring
  exact_mod_cast hR
