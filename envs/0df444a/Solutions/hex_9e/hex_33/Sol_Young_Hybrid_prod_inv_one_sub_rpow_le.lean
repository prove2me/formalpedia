-- Prove2me | solution 1 for Young.Hybrid.prod_inv_one_sub_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:43:38.654662+00:00
-- url     : https://prove2.me/submissions/af9c4329-fb82-4397-9621-ffc86f386223

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Theorems.hex_d6.hex_ba.Thm_Young_Hybrid_inv_one_sub_rpow_le
import Mathlib

/-!
# Counting smooth numbers: `#{n ≤ X : n ∣ m^∞} ≪_ε (Xm)^ε`

`card_smooth_le_rpow`: for every `ε > 0` there is `C` with
`#{1 ≤ n ≤ X : every prime factor of n divides m} ≤ C X^ε m^ε`.

This is Rankin's trick: the count is at most `∑ (X/n)^ε ≤ X^ε ∏_{p ∣ m} (1 - p^{-ε})⁻¹`
(Mathlib's Euler product over `factoredNumbers`), and a local factor is at most `p^ε` when
`p^ε ≥ 2` and at most `(1 - 2^{-ε})⁻¹ p^ε` otherwise; there are at most `2^{1/ε} + 1` primes of
the second kind.

In the blueprint this bounds the multiplicity of the gcd parametrization (the paper's (5.18)
holds with a factor `N^ε`) and the number of `r₀ ∣ (kg₁g₂)^∞` and `r_g ∣ (g₁g₂)^∞`.
-/

open Finset Real

namespace Young.Hybrid













end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- `∏_{p ∣ m} (1 - p^{-ε})⁻¹ ≪_ε m^ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, m ≠ 0 →
      ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ ≤ C * (m : ℝ) ^ ε := by
  set c : ℝ := (1 - (2 : ℝ) ^ (-ε))⁻¹ with hc
  have h2lt : (2 : ℝ) ^ (-ε) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2pos : 0 < (2 : ℝ) ^ (-ε) := by positivity
  have hc1 : 1 ≤ c := by
    rw [hc]; exact one_le_inv₀ (by linarith) |>.2 (by linarith)
  set B : ℕ := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ with hB
  refine ⟨c ^ (B + 1), one_le_pow₀ hc1, fun m hm ↦ ?_⟩
  set f : ℕ → ℝ := fun p ↦ if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else c with hf
  have hsmall : m.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε) ⊆ range (B + 1) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    push Not at hp
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have := rpow_le_rpow (by positivity) hp.2.le (show 0 ≤ 1 / ε by positivity)
    rwa [← rpow_mul hp0, mul_one_div_cancel hε.ne', rpow_one] at this
  have hprodf : ∏ p ∈ m.primeFactors, f p ≤ c ^ (B + 1) := by
    rw [← prod_filter_mul_prod_filter_not m.primeFactors (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε)]
    have e1 : ∏ p ∈ m.primeFactors.filter (fun p : ℕ ↦ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p = 1 :=
      prod_eq_one fun p hp ↦ by simp only [hf]; rw [if_pos (mem_filter.1 hp).2]
    have e2 : ∏ p ∈ m.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε), f p =
        c ^ #(m.primeFactors.filter (fun p : ℕ ↦ ¬ (2 : ℝ) ≤ (p : ℝ) ^ ε)) := by
      rw [← prod_const]
      exact prod_congr rfl fun p hp ↦ by simp only [hf]; rw [if_neg (mem_filter.1 hp).2]
    rw [e1, e2, one_mul]
    exact pow_le_pow_right₀ hc1 ((card_le_card hsmall).trans (by simp))
  have hrad : ∏ p ∈ m.primeFactors, (p : ℝ) ^ ε ≤ (m : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
    refine rpow_le_rpow (by positivity) ?_ hε.le
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  calc ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹
      ≤ ∏ p ∈ m.primeFactors, f p * (p : ℝ) ^ ε :=
        prod_le_prod (fun p hp ↦ by
            have := rpow_lt_one_of_one_lt_of_neg
              (show (1 : ℝ) < p by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
              (show -ε < 0 by linarith)
            exact (inv_pos.2 (by linarith)).le)
          fun p hp ↦ inv_one_sub_rpow_le hε (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ m.primeFactors, f p) * ∏ p ∈ m.primeFactors, (p : ℝ) ^ ε := prod_mul_distrib
    _ ≤ c ^ (B + 1) * (m : ℝ) ^ ε :=
        mul_le_mul hprodf hrad (prod_nonneg fun _ _ ↦ by positivity) (by positivity)
