-- Prove2me | solution 2 for Arxiv2401_10389.linearized_forward_model
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T15:19:56.064141+00:00
-- url     : https://prove2.me/submissions/2053c0d3-97c8-414b-adcd-71593596566f

import Mathlib
import Definitions.hex_e4.hex_4c.Def_Arxiv2401_10389_Basic

open Matrix Filter Topology Asymptotics
open Arxiv2401_10389
theorem solution {Ne Ns : ℕ} (R : Matrix (Fin Ne) (Fin Ns) ℂ) (γ : Fin Ns → ℂ)
    (T : Matrix (Fin Ne) (Fin Ns) ℂ) (u₀ : Fin Ne → ℂ) :
    (∀ u : Fin Ne → ℂ, linearOperator R γ T u₀ *ᵥ augment u =
      forwardModel R γ T u₀ + forwardGradient R γ T u₀ *ᵥ (u - u₀)) ∧
    ((fun u => forwardModel R γ T u - linearOperator R γ T u₀ *ᵥ augment u)
      =o[𝓝 u₀] (fun u => u - u₀)) ∧
    forwardModel R γ T (fun _ => 1) = unaberratedSignal R γ T := by
  set H := transferMatrix R γ T
  have hD : HasFDerivAt (forwardModel R γ T)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (forwardGradient R γ T u₀))) u₀ := by
    have hlin : HasFDerivAt (fun v : Fin Ne → ℂ => H *ᵥ v)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' H)) u₀ := by
      have := (LinearMap.toContinuousLinearMap (Matrix.toLin' H)).hasFDerivAt (x := u₀)
      simpa using this
    have hprod := (hasFDerivAt_id (𝕜 := ℂ) u₀).mul hlin
    have heq : (id u₀ • LinearMap.toContinuousLinearMap (Matrix.toLin' H) +
        (H *ᵥ u₀) • ContinuousLinearMap.id ℂ (Fin Ne → ℂ)) =
        LinearMap.toContinuousLinearMap (Matrix.toLin' (forwardGradient R γ T u₀)) := by
      ext v m
      simp [forwardGradient, H, Matrix.mulVec, dotProduct, Matrix.diagonal, Matrix.mul_apply,
        Finset.mul_sum]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    exact hprod.congr_fderiv heq
  have h1 : ∀ u : Fin Ne → ℂ, linearOperator R γ T u₀ *ᵥ augment u =
      forwardModel R γ T u₀ + forwardGradient R γ T u₀ *ᵥ (u - u₀) := by
    intro u
    funext m
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.add_apply]
    have hl : ∀ k : Fin Ne, linearOperator R γ T u₀ m (Fin.castSucc k) =
        forwardGradient R γ T u₀ m k := by
      intro k; simp [linearOperator]
    have ha : ∀ k : Fin Ne, augment u (Fin.castSucc k) = u k := by
      intro k; simp [augment]
    have hlast : linearOperator R γ T u₀ m (Fin.last Ne) =
        forwardModel R γ T u₀ m - (forwardGradient R γ T u₀ *ᵥ u₀) m := by
      simp [linearOperator]
    have hal : augment u (Fin.last Ne) = 1 := by simp [augment]
    simp only [hl, ha, hlast, hal, mul_one, Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib]
    ring
  refine ⟨h1, ?_, ?_⟩
  · have := hD.isLittleO
    refine this.congr_left (fun u => ?_)
    rw [h1 u]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    abel
  · funext m
    simp [forwardModel, unaberratedSignal, H, transferMatrix, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.diagonal]
    rw [Finset.sum_comm]


