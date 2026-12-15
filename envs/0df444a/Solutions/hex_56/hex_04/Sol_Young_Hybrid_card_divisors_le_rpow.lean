-- Prove2me | solution 1 for Young.Hybrid.card_divisors_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:40:15.937538+00:00
-- url     : https://prove2.me/submissions/15809090-386e-412a-a8f7-8a019f0ea528

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Theorems.hex_3e.hex_cf.Thm_Young_Hybrid_add_one_le_local
import Mathlib

/-!
# The divisor bound `τ(n) ≪_ε n^ε`

`card_divisors_le_rpow`: for every `ε > 0` there is `C` with `#n.divisors ≤ C n^ε` for all
`n ≥ 1`. The proof is the usual one: `τ(n) / n^ε = ∏_{p^a ∥ n} (a + 1) / p^{aε}`; a factor is at
most `1` when `p^ε ≥ 2`, and at most `c = 1 + 1/(ε log 2)` otherwise, and there are at most
`2^{1/ε} + 1` primes with `p^ε < 2`.
-/

open Finset Real

namespace Young.Hybrid

theorem card_divisors_eq_prod {n : ℕ} (hn : n ≠ 0) :
    #n.divisors = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp

theorem prod_primeFactors_pow_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this







end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- **The divisor bound** `τ(n) ≪_ε n^ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set c : ℝ := 1 + 1 / (ε * log 2) with hc
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hc1 : 1 ≤ c := by have : 0 ≤ 1 / (ε * log 2) := by positivity
                         linarith
  set B : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ with hB
  refine ⟨c ^ (B + 1), one_le_pow₀ hc1, fun n hn ↦ ?_⟩
  set f : ℕ → ℝ := fun p ↦ if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else c with hf
  have hf1 : ∀ p, 1 ≤ f p := fun p ↦ by simp only [hf]; split_ifs <;> linarith
  have hsmall : n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε) ⊆ range (B + 1) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    push Not at hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have := rpow_le_rpow (by positivity) hp.2.le (show 0 ≤ 1 / ε by positivity)
    rwa [← rpow_mul hp0, mul_one_div_cancel hε.ne', rpow_one] at this
  have hprodf : ∏ p ∈ n.primeFactors, f p ≤ c ^ (B + 1) := by
    rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε)]
    have e1 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p = 1 :=
      prod_eq_one fun p hp ↦ by simp only [hf]; rw [if_pos (mem_filter.1 hp).2]
    have e2 : ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p =
        c ^ #(n.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε)) := by
      rw [← prod_const]
      exact prod_congr rfl fun p hp ↦ by simp only [hf]; rw [if_neg (mem_filter.1 hp).2]
    rw [e1, e2, one_mul]
    refine pow_le_pow_right₀ hc1 ?_
    exact (card_le_card hsmall).trans (by simp)
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    congr 1
    exact_mod_cast (prod_primeFactors_pow_eq hn).symm
  rw [card_divisors_eq_prod hn, hn']
  push_cast
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, f p * ((p : ℝ) ^ n.factorization p) ^ ε :=
        prod_le_prod (fun _ _ ↦ by positivity)
          fun p hp ↦ add_one_le_local hε (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, f p) * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε :=
        prod_mul_distrib
    _ ≤ c ^ (B + 1) * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ ε :=
        mul_le_mul_of_nonneg_right hprodf (prod_nonneg fun _ _ ↦ by positivity)
