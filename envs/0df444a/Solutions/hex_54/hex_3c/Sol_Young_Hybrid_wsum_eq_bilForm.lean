-- Prove2me | solution 1 for Young.Hybrid.wsum_eq_bilForm
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:53:05.175625+00:00
-- url     : https://prove2.me/submissions/efc1c81f-4554-436a-9bc4-7dcfbdf77028

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Theorems.hex_df.hex_6f.Thm_Young_Hybrid_bilForm_base
import Theorems.hex_76.hex_b5.Thm_Young_Hybrid_bilForm_tsum
import Mathlib

/-!
# The quadratic form as a bilinear form (Theorem 1.5, stage E2)

`bilForm_tsum`: the bilinear form of `K = Σ'_d K_d` is `Σ'_d` of the bilinear forms.
`wsum_eq_bilForm`: `Σ'_c w(c) |Σ_j ∫ β_j Λ_j(·, c)|² = bilForm J J (Σ'_c w(c) \bar Λ Λ) β β` for
summable weights `w ≥ 0` and `|Λ| ≤ 1`. With `Λ = λ_{χθ,t}` and `w = w(mn/N)` this is the dual
quadratic form `S_∞` with the pair kernel.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}





end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*} {J₁ : Finset ι₁} {J₂ : Finset ι₂}

/-- **The weighted quadratic form of the side sums as a bilinear form.** -/
theorem solution {κ : Type*} [Countable κ] (J : Finset ι) (Λ : ι → ℝ → κ → ℂ)
    (hΛ : ∀ j c, Continuous fun t ↦ Λ j t c) (hΛ1 : ∀ j t c, ‖Λ j t c‖ ≤ 1) (w : κ → ℝ)
    (hw : ∀ c, 0 ≤ w c) (hws : Summable w) {β : ι → ℝ → ℂ} (hβ : BetaOK β) :
    ((∑' c, w c * ‖sideSum J β Λ c‖ ^ 2 : ℝ) : ℂ) =
      bilForm J J (fun j₁ t₁ j₂ t₂ ↦ ∑' c, (w c : ℂ) * (conj (Λ j₁ t₁ c) * Λ j₂ t₂ c)) β β := by
  classical
  rw [bilForm_tsum (fun c j₁ t₁ j₂ t₂ ↦ (w c : ℂ) * (conj (Λ j₁ t₁ c) * Λ j₂ t₂ c))
    (fun _ _ _ _ ↦ rfl) (fun c j₁ j₂ ↦ ?_) hws (fun c j₁ t₁ j₂ t₂ ↦ ?_) hβ hβ]
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun c ↦ ?_
    have := bilForm_base (J₁ := J) (J₂ := J) {c} (fun c ↦ (w c : ℂ)) hΛ hΛ hβ hβ
    simp only [sum_singleton] at this
    rw [this, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; ring
  · exact continuous_const.mul ((Complex.continuous_conj.comp
      ((hΛ j₁ c).comp continuous_fst)).mul ((hΛ j₂ c).comp continuous_snd))
  · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hw c)]
    exact mul_le_of_le_one_right (hw c)
      (mul_le_one₀ (hΛ1 _ _ _) (norm_nonneg _) (hΛ1 _ _ _))
