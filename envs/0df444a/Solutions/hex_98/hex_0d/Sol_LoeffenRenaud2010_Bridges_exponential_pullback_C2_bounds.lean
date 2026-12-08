-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.exponential_pullback_C2_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:27:44.990129+00:00
-- url     : https://prove2.me/submissions/5f42e395-9f44-470a-89d9-81445274c614

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped ContDiff
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (hF : ContDiff ℝ 2 f) (hG : ContDiff ℝ 2 g)
    (B a b c : ℝ)
    (h₀ : ∀ t ∈ Icc 0 (Real.exp B), |f t-g t| ≤ a)
    (h₁ : ∀ t ∈ Icc 0 (Real.exp B), |deriv f t-deriv g t| ≤ b)
    (h₂ : ∀ t ∈ Icc 0 (Real.exp B), |deriv (deriv f) t-deriv (deriv g) t| ≤ c) :
    let F := fun z => f (Real.exp z)
    let G := fun z => g (Real.exp z)
    ∀ z ≤ B, |F z-G z| ≤ a ∧
      |deriv F z-deriv G z| ≤ b*Real.exp B ∧
      |deriv (deriv F) z-deriv (deriv G) z| ≤ c*(Real.exp B)^2+b*Real.exp B := by
  let F := fun z => f (Real.exp z)
  let G := fun z => g (Real.exp z)
  have D (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (z : ℝ) :
      deriv (fun z => u (Real.exp z)) z = deriv u (Real.exp z)*Real.exp z := by
    exact ((hu.differentiable (by norm_num) (Real.exp z)).hasDerivAt.comp z
      (Real.hasDerivAt_exp z)).deriv
  have DD (u : ℝ → ℝ) (hu : ContDiff ℝ 2 u) (z : ℝ) :
      deriv (deriv (fun z => u (Real.exp z))) z =
        deriv (deriv u) (Real.exp z)*(Real.exp z)^2+deriv u (Real.exp z)*Real.exp z := by
    have hu' : ContDiff ℝ 1 (deriv u) := (show ContDiff ℝ (1+1) u from hu).deriv'
    have h := ((hu'.differentiable (by norm_num) (Real.exp z)).hasDerivAt.comp z
      (Real.hasDerivAt_exp z)).mul (Real.hasDerivAt_exp z)
    rw [show deriv (fun z => u (Real.exp z)) = fun z => deriv u (Real.exp z)*Real.exp z from
      funext (D u hu)]
    change HasDerivAt (fun z => deriv u (Real.exp z)*Real.exp z) _ z at h
    rw [h.deriv]
    simp only [Function.comp_apply]
    ring
  change ∀ z ≤ B, |F z-G z| ≤ a ∧ _ ∧ _
  intro z hz
  have hze : Real.exp z ≤ Real.exp B := Real.exp_le_exp.mpr hz
  have hp : Real.exp z ∈ Icc 0 (Real.exp B) := ⟨Real.exp_nonneg _,hze⟩
  have hbn : 0 ≤ b := (abs_nonneg _).trans (h₁ _ hp)
  have hcn : 0 ≤ c := (abs_nonneg _).trans (h₂ _ hp)
  have hD₁ : |deriv f (Real.exp z)-deriv g (Real.exp z)| *Real.exp z ≤ b*Real.exp B :=
    mul_le_mul (h₁ _ hp) hze (Real.exp_nonneg _) hbn
  have hEsq : (Real.exp z)^2 ≤ (Real.exp B)^2 := by nlinarith [Real.exp_nonneg z,Real.exp_nonneg B]
  have hD₂ : |deriv (deriv f) (Real.exp z)-deriv (deriv g) (Real.exp z)| *(Real.exp z)^2
      ≤ c*(Real.exp B)^2 :=
    mul_le_mul (h₂ _ hp) hEsq (sq_nonneg _) hcn
  refine ⟨h₀ _ hp,?_ ,?_⟩
  · change |deriv (fun z => f (Real.exp z)) z-deriv (fun z => g (Real.exp z)) z| ≤ _
    rw [D f hF,D g hG,← sub_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact hD₁
  · change |deriv (deriv (fun z => f (Real.exp z))) z-deriv (deriv (fun z => g (Real.exp z))) z| ≤ _
    rw [DD f hF,DD g hG]
    rw [show deriv (deriv f) (Real.exp z)*(Real.exp z)^2+deriv f (Real.exp z)*Real.exp z-
        (deriv (deriv g) (Real.exp z)*(Real.exp z)^2+deriv g (Real.exp z)*Real.exp z) =
        (deriv (deriv f) (Real.exp z)-deriv (deriv g) (Real.exp z))*(Real.exp z)^2+
        (deriv f (Real.exp z)-deriv g (Real.exp z))*Real.exp z by ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (sq_nonneg (Real.exp z)),abs_of_nonneg (Real.exp_nonneg z)]
    exact add_le_add hD₂ hD₁
