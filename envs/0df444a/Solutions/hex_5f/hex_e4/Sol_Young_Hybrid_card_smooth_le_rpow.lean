-- Prove2me | solution 1 for Young.Hybrid.card_smooth_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:45:02.519138+00:00
-- url     : https://prove2.me/submissions/cbd63935-74ca-469a-8f96-d1ac9a580fdd

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Theorems.hex_9e.hex_33.Thm_Young_Hybrid_prod_inv_one_sub_rpow_le
import Theorems.hex_39.hex_05.Thm_Young_Hybrid_sum_rpow_neg_le_prod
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

/-- **Smooth numbers are sparse**: `#{1 ≤ n ≤ X : n ∣ m^∞} ≪_ε X^ε m^ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (X : ℝ), m ≠ 0 → 1 ≤ X →
      (#((Icc 1 ⌊X⌋₊).filter fun n ↦ n.primeFactors ⊆ m.primeFactors) : ℝ) ≤
        C * X ^ ε * (m : ℝ) ^ ε := by
  obtain ⟨C, hC, hprod⟩ := prod_inv_one_sub_rpow_le hε
  refine ⟨C, hC, fun m X hm hX ↦ ?_⟩
  set S := (Icc 1 ⌊X⌋₊).filter fun n ↦ n.primeFactors ⊆ m.primeFactors with hSdef
  have hS : ∀ n ∈ S, n ≠ 0 ∧ n.primeFactors ⊆ m.primeFactors := by
    intro n hn
    rw [hSdef, mem_filter, mem_Icc] at hn
    exact ⟨by omega, hn.2⟩
  have hX0 : 0 < X := by linarith
  have h1 : (#S : ℝ) ≤ ∑ n ∈ S, X ^ ε * (n : ℝ) ^ (-ε) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_le_sum fun n hn ↦ ?_
    rw [hSdef, mem_filter, mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
    have hnX : (n : ℝ) ≤ X := (Nat.cast_le.2 hn.1.2).trans (Nat.floor_le hX0.le)
    rw [rpow_neg (by linarith), ← div_eq_mul_inv, ← div_rpow hX0.le (by linarith)]
    exact one_le_rpow ((one_le_div (by linarith)).2 hnX) hε.le
  rw [← mul_sum] at h1
  calc (#S : ℝ) ≤ X ^ ε * ∑ n ∈ S, (n : ℝ) ^ (-ε) := h1
    _ ≤ X ^ ε * (C * (m : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left ((sum_rpow_neg_le_prod hε m S hS).trans (hprod m hm))
          (by positivity)
    _ = C * X ^ ε * (m : ℝ) ^ ε := by ring
