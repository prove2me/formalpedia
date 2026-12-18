-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_4_2_gradient_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:26:54.052505+00:00
-- url     : https://prove2.me/submissions/cdcd1b3f-8515-4887-9527-cc7185fe4350

import Mathlib

theorem solution {P : Type} [Fintype P] [DecidableEq P]
    (Ψ : (P → ℝ) → ℝ) (DΨ : (P → ℝ) → ((P → ℝ) →L[ℝ] ℝ)) (g : (P → ℝ) → (P → ℝ)) (κ : ℝ)
    (hD : ∀ x, HasFDerivAt Ψ (DΨ x) x) (hg : ∀ x p, g x p = DΨ x (Pi.single p 1))
    (hhom : ∀ α : ℝ, 0 < α → ∀ x, Ψ (α • x) = α ^ (κ + 1) * Ψ x) :
    ∀ α : ℝ, 0 < α → ∀ x, g (α • x) = α ^ κ • g x := by
  intro α hα x
  have hfun : (fun z => Ψ (α • z)) = fun z => α ^ (κ + 1) * Ψ z := funext (hhom α hα)
  have h1 : HasFDerivAt (fun z => Ψ (α • z)) ((DΨ (α • x)).comp (α • ContinuousLinearMap.id ℝ (P → ℝ))) x := by
    have hs : HasFDerivAt (fun z : P → ℝ => α • z) (α • ContinuousLinearMap.id ℝ (P → ℝ)) x :=
      (hasFDerivAt_id x).const_smul α
    exact (hD (α • x)).comp x hs
  have h2 : HasFDerivAt (fun z => α ^ (κ + 1) * Ψ z) (α ^ (κ + 1) • DΨ x) x :=
    (hD x).const_mul (α ^ (κ + 1))
  rw [hfun] at h1
  have heq := h1.unique h2
  funext p
  have hp := congrArg (fun L : (P → ℝ) →L[ℝ] ℝ => L (Pi.single p 1)) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hp
  rw [← hg, ← hg] at hp
  simp only [Pi.smul_apply, smul_eq_mul]
  have hpow : α ^ (κ + 1) = α * α ^ κ := by
    rw [Real.rpow_add hα, Real.rpow_one]; ring
  rw [hpow] at hp
  have := mul_left_cancel₀ hα.ne' (hp.trans (mul_assoc _ _ _))
  exact this
