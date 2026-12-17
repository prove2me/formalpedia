-- Prove2me | solution 1 for Young.Hybrid.BilBound.congr
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:32.010977+00:00
-- url     : https://prove2.me/submissions/e73ae316-2579-49c5-adaa-a307b108ab18

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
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

theorem solution {K K' : ι₁ → ℝ → ι₂ → ℝ → ℂ} {B : ℝ} (h : BilBound J₁ J₂ S₁ S₂ K B)
    (hK : ∀ j₁ t₁ j₂ t₂, K j₁ t₁ j₂ t₂ = K' j₁ t₁ j₂ t₂) : BilBound J₁ J₂ S₁ S₂ K' B := by
  intro β₁ β₂ h₁ h₂
  have e : bilForm J₁ J₂ K' β₁ β₂ = bilForm J₁ J₂ K β₁ β₂ := by simp only [bilForm, hK]
  rw [e]; exact h β₁ β₂ h₁ h₂
