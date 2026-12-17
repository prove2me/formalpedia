-- Prove2me | solution 1 for Young.Hybrid.bilBound_base
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:23:48.341487+00:00
-- url     : https://prove2.me/submissions/3f0c42d0-c008-4433-bd63-0d924d0b1700

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Theorems.hex_df.hex_6f.Thm_Young_Hybrid_bilForm_base
import Theorems.hex_74.hex_b7.Thm_Young_Hybrid_bnrm_nonneg
import Mathlib

/-!
# A calculus of bilinear bounds (Theorem 1.5, stage E2)

For finite index sets `J₁, J₂` and a kernel `K(j₁, t₁, j₂, t₂)`, `BilBound J₁ J₂ S₁ S₂ K B` says
`|Σ_{j₁, j₂} ∫∫ \bar β₁(j₁, t₁) β₂(j₂, t₂) K(j₁, t₁, j₂, t₂)| ≤ B ‖β₁‖ ‖β₂‖` for all continuous,
compactly supported `β₁, β₂`. The error terms of the functional-equation side are built from a base
kernel `Σ_c f(c) \bar Λ₁ Λ₂` (bounded by the large sieve, `bilBound_base`) by multiplying with side
factors (`bilBound_side`), finite sums, sums over `d` (`bilBound_tsum`) and integrals
(`bilBound_integral`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*}

























variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}















































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {ι ι₁ ι₂ : Type*}
variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}

/-- **The base bound** (large sieve on both sides and Cauchy–Schwarz). -/
theorem solution {κ : Type*} (P : Finset κ) (f : κ → ℂ) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ c ∈ P, ‖f c‖ ≤ F)
    {Λ₁ : ι₁ → ℝ → κ → ℂ} {Λ₂ : ι₂ → ℝ → κ → ℂ} (hΛ₁ : ∀ j c, Continuous fun t ↦ Λ₁ j t c)
    (hΛ₂ : ∀ j c, Continuous fun t ↦ Λ₂ j t c) {D₁ D₂ : ℝ} (s₁ : SideSieve J₁ S₁ Λ₁ P D₁)
    (s₂ : SideSieve J₂ S₂ Λ₂ P D₂) :
    BilBound J₁ J₂ S₁ S₂ (fun j₁ t₁ j₂ t₂ ↦ ∑ c ∈ P, f c * (conj (Λ₁ j₁ t₁ c) * Λ₂ j₂ t₂ c))
      (F * Real.sqrt D₁ * Real.sqrt D₂) := by
  intro β₁ β₂ h₁' h₂'
  have h₁ := h₁'.1
  have h₂ := h₂'.1
  rw [bilForm_base P f hΛ₁ hΛ₂ h₁ h₂]
  set A₁ := sideSum J₁ β₁ Λ₁
  set A₂ := sideSum J₂ β₂ Λ₂
  calc ‖∑ c ∈ P, f c * (conj (A₁ c) * A₂ c)‖ ≤ ∑ c ∈ P, F * (‖A₁ c‖ * ‖A₂ c‖) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hF c hc) (by positivity)
    _ = F * ∑ c ∈ P, ‖A₁ c‖ * ‖A₂ c‖ := by rw [mul_sum]
    _ ≤ F * (Real.sqrt (∑ c ∈ P, ‖A₁ c‖ ^ 2) * Real.sqrt (∑ c ∈ P, ‖A₂ c‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hF0
    _ ≤ F * (Real.sqrt (D₁ * bnrm J₁ β₁ ^ 2) * Real.sqrt (D₂ * bnrm J₂ β₂ ^ 2)) := by
        gcongr
        · exact s₁ β₁ h₁'
        · exact s₂ β₂ h₂'
    _ = _ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_mul' _ (sq_nonneg _),
          Real.sqrt_sq (bnrm_nonneg _ _), Real.sqrt_sq (bnrm_nonneg _ _)]
        ring
