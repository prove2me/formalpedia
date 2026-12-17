-- Prove2me | solution 1 for Young.Hybrid.zeta_growth
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:14:16.110291+00:00
-- url     : https://prove2.me/submissions/89439ebb-8e7f-46e4-999d-e930c285aff2

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_3d.hex_9e.Thm_Young_Hybrid_LSeries_etaF
import Theorems.hex_2f.hex_cb.Thm_Young_Hybrid_norm_riemannZeta_le
import Theorems.hex_9e.hex_17.Thm_Young_Hybrid_periodic_growth_prime
import Mathlib

/-!
# Polynomial growth of Dirichlet series with periodic coefficients (Theorem 1.5, stage B)

Let `f : ℕ → ℂ` be `N`-periodic with `Σ_{k=1}^N f(k) = 0`. Write `S(n) = Σ_{k ≤ n} f(k)`,
`c₀ = (1/N) Σ_{j=1}^N S(j)` and `T(n) = Σ_{j ≤ n} (S(j) - c₀)`. Both `S` and `T` are periodic,
hence bounded. Summing by parts twice,
`Σ f(n) n^{-s} = c₀ + Σ_n T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})` for `Re s > 1`
(`LSeries_eq_c0_add`), and the right side is holomorphic on `Re s > -1`, where the second difference
is `≪ |s||s+1| n^{-Re s - 2}`. Hence the continuation is `≪ 1 + |s||s+1|` on `Re s ≥ -1/2`.
-/

open Finset Complex

namespace Young.Hybrid

section Periodic

variable {N : ℕ} (f : ℕ → ℂ)









variable {f}









end Periodic

/-! ### The second summation by parts -/









variable {f : ℕ → ℂ}













/-! ### The second difference is small -/







/-! ### The continuation and its growth -/













/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/







theorem isOpen_slitW : IsOpen slitW :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re))

theorem isPreconnected_slitW : IsPreconnected slitW := by
  have h0 : (0 : ℂ) ∈ slitW := ⟨by simp, by simp⟩
  refine (StarConvex.isPathConnected (a := 0) ?_ h0).isConnected.isPreconnected
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add]
  obtain ⟨hz1, hz2⟩ := hz
  simp only [Set.mem_setOf_eq, not_and, not_le] at hz1 hz2
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_setOf_eq, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hb1 : b ≤ 1 := by linarith
    rcases le_or_gt 0 z.re with h | h
    · nlinarith
    · nlinarith
  · simp only [Set.mem_setOf_eq, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      mul_im, add_zero, not_and, not_le]
    intro him
    rcases mul_eq_zero.mp him with h | h
    · rw [h]; norm_num
    · have := hz2 h
      nlinarith





end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

/-- **Polynomial growth of `ζ`**: `|ζ(s)| ≤ C (1 + |s|)² + 1/|s - 1|` on `Re s ≥ -1/2`, `s ≠ 1`. -/
theorem solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ C * (1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹ := by
  have hf : ∀ n, etaF (n + 2) = etaF n := fun n ↦ by simp [etaF, pow_succ]
  have h0 : ∑ k ∈ range 2, etaF (k + 1) = 0 := by simp [etaF, sum_range_succ]; norm_num
  have hW : slitW ⊆ {s | -1 < s.re} := fun s hs ↦ hs.1
  have hz₀ : (2 + I : ℂ) ∈ slitW := ⟨by simp; norm_num, by simp⟩
  have hne : ∀ s ∈ slitW, s ≠ 1 := fun s hs h ↦ hs.2 ⟨by simp [h], by simp [h]⟩
  have hL : DifferentiableOn ℂ (fun s ↦ (1 - 2 ^ (1 - s)) * riemannZeta s) slitW := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).sub differentiableAt_id
      |>.const_cpow (Or.inl two_ne_zero))).mul (differentiableAt_riemannZeta (hne s hs))
  obtain ⟨C₁, hC₁, hb⟩ := periodic_growth_prime (f := etaF) (N := 2) two_pos hf h0 isOpen_slitW
    isPreconnected_slitW hW hz₀ (by norm_num) hL fun s hs ↦ (LSeries_etaF hs).symm
  refine ⟨3 * C₁ + 2, by positivity, fun s hs hs1 ↦ ?_⟩
  rcases le_or_gt s.re (1 / 2) with hre | hre
  · have hsW : s ∈ slitW := ⟨by simp; linarith, fun h ↦ by linarith [h.2]⟩
    have hb' := hb s hsW hs
    -- `|1 - 2^{1-s}| ≥ √2 - 1 ≥ 1/3`
    have hpow : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos two_pos]; simp
    have h2 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 - s.re) := by
      have : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 - s.re) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine le_trans ?_ this
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hlow : (1 / 3 : ℝ) ≤ ‖1 - (2 : ℂ) ^ (1 - s)‖ := by
      have := norm_sub_norm_le ((2 : ℂ) ^ (1 - s)) 1
      rw [norm_one, hpow, norm_sub_rev] at this
      linarith
    rw [norm_mul] at hb'
    have hz : ‖riemannZeta s‖ ≤ 3 * (C₁ * (1 + ‖s‖) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hlow (norm_nonneg (riemannZeta s))
      linarith
    have : 0 ≤ ‖s - 1‖⁻¹ := by positivity
    nlinarith [sq_nonneg (1 + ‖s‖)]
  · have hz := norm_riemannZeta_le (ε := 1 / 2) (by norm_num) hre.le hs1
    have hs2 : 1 + ‖s‖ / (1 / 2) ≤ 2 * (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
    have : 0 ≤ C₁ * (1 + ‖s‖) ^ 2 := by positivity
    nlinarith
