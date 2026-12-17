-- Prove2me | solution 1 for Young.Hybrid.norm_sum_far_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:42.910354+00:00
-- url     : https://prove2.me/submissions/66222173-65d9-4814-a7e2-4acf5eb1c5aa

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Theorems.hex_0c.hex_07.Thm_Young_Hybrid_norm_wHat_mul_pow_le
import Mathlib

/-!
# Truncation in `log(m₁/m₂)` (blueprint, Prop. 5.5, Step 5)

`norm_sum_far_le`: a bilinear sum `Σ_{x,y} c_{xy} α_x \bar α_y W_T(L(x, y))` restricted to
`|L| > Λ`, with `|c_{xy}| ≤ K`, is at most `K C T^{1-n} Λ^{-n} #pairs ‖α‖²`. With
`Λ = T^{-1}(QkTN)^ε` and `n` large this is the paper's negligible `E_∞`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid



end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Far terms are negligible.** -/
theorem solution (w : YWeight) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T Λ N K : ℝ) (α : ℕ × ℕ → ℂ) (c : ℕ × ℕ → ℕ × ℕ → ℂ), 0 < T → 0 < Λ →
      (∀ x y, ‖c x y‖ ≤ K) →
      ‖∑ x ∈ pairs N, ∑ y ∈ pairs N, if Λ < |logRatio x y| then
          c x y * α x * conj (α y) * wHat w T (logRatio x y) else 0‖ ≤
        K * (C * T / T ^ n / Λ ^ n) * (#(pairs N) * ∑ x ∈ pairs N, ‖α x‖ ^ 2) := by
  obtain ⟨C, hC, hCb⟩ := norm_wHat_mul_pow_le w n
  refine ⟨C, hC, fun T Λ N K α c hT hΛ hc ↦ ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hc (0, 0) (0, 0))
  set E := C * T / T ^ n / Λ ^ n
  have hE : 0 ≤ E := by positivity
  have hW : ∀ L : ℝ, Λ < |L| → ‖wHat w T L‖ ≤ E := by
    intro L hL
    have h1 := hCb T hT L
    have hLn : Λ ^ n ≤ |L| ^ n := pow_le_pow_left₀ hΛ.le hL.le n
    have hpos : 0 < Λ ^ n := by positivity
    rw [le_div_iff₀ hpos]
    calc ‖wHat w T L‖ * Λ ^ n ≤ ‖wHat w T L‖ * |L| ^ n :=
          mul_le_mul_of_nonneg_left hLn (norm_nonneg _)
      _ ≤ C * T / T ^ n := h1
  have hpt : ∀ x y, ‖if Λ < |logRatio x y| then
      c x y * α x * conj (α y) * wHat w T (logRatio x y) else 0‖ ≤
      K * E * ((‖α x‖ ^ 2 + ‖α y‖ ^ 2) / 2) := by
    intro x y
    split_ifs with h
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
      have h1 := hc x y
      have h2 := hW _ h
      have h3 : ‖α x‖ * ‖α y‖ ≤ (‖α x‖ ^ 2 + ‖α y‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖α x‖ - ‖α y‖)]
      calc ‖c x y‖ * ‖α x‖ * ‖α y‖ * ‖wHat w T (logRatio x y)‖
          = ‖c x y‖ * ‖wHat w T (logRatio x y)‖ * (‖α x‖ * ‖α y‖) := by ring
        _ ≤ K * E * ((‖α x‖ ^ 2 + ‖α y‖ ^ 2) / 2) := by gcongr
    · rw [norm_zero]; positivity
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun x _ ↦ norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hpt x y).trans (le_of_eq ?_)
  have h2 : ∑ x ∈ pairs N, ∑ y ∈ pairs N, (‖α x‖ ^ 2 + ‖α y‖ ^ 2) / 2 =
      #(pairs N) * ∑ x ∈ pairs N, ‖α x‖ ^ 2 := by
    simp only [add_div, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div]
    ring
  rw [← h2, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
