-- Prove2me | solution 1 for Arxiv2401_10389.linearized_forward_model
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T15:18:44.264661+00:00
-- url     : https://prove2.me/submissions/da1affe2-320d-46bb-af36-e8db884a0869

import Definitions.hex_e4.hex_4c.Def_Arxiv2401_10389_Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin

open Matrix Arxiv2401_10389 Filter Topology Asymptotics

theorem solution {Ne Ns : ℕ} (R : Matrix (Fin Ne) (Fin Ns) ℂ) (γ : Fin Ns → ℂ)
    (T : Matrix (Fin Ne) (Fin Ns) ℂ) (u₀ : Fin Ne → ℂ) :
    (∀ u : Fin Ne → ℂ, linearOperator R γ T u₀ *ᵥ augment u =
      forwardModel R γ T u₀ + forwardGradient R γ T u₀ *ᵥ (u - u₀)) ∧
    ((fun u => forwardModel R γ T u - linearOperator R γ T u₀ *ᵥ augment u)
      =o[𝓝 u₀] (fun u => u - u₀)) ∧
    forwardModel R γ T (fun _ => 1) = unaberratedSignal R γ T := by
  have affine (u : Fin Ne → ℂ) :
      linearOperator R γ T u₀ *ᵥ augment u =
        forwardModel R γ T u₀ + forwardGradient R γ T u₀ *ᵥ (u - u₀) := by
    funext i
    rw [Matrix.mulVec_sub]
    change (∑ j : Fin (Ne + 1), linearOperator R γ T u₀ i j * augment u j) = _
    rw [Fin.sum_univ_castSucc]
    simp only [linearOperator, augment, Fin.val_castSucc, Fin.val_last, Fin.is_lt,
      lt_self_iff_false, dite_true, dite_false, mul_one, Pi.add_apply, Pi.sub_apply]
    change (forwardGradient R γ T u₀ *ᵥ u) i +
        (forwardModel R γ T u₀ i - (forwardGradient R γ T u₀ *ᵥ u₀) i) = _
    abel
  refine ⟨affine, ?_, ?_⟩
  · have deriv : HasFDerivAt (forwardModel R γ T)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (forwardGradient R γ T u₀))) u₀ := by
      let H := transferMatrix R γ T
      let L : (Fin Ne → ℂ) →L[ℂ] (Fin Ne → ℂ) := LinearMap.toContinuousLinearMap (Matrix.toLin' H)
      apply hasFDerivAt_pi'.2
      intro i
      let e : (Fin Ne → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
      have hrow : e.comp (LinearMap.toContinuousLinearMap (Matrix.toLin' (forwardGradient R γ T u₀))) =
          e u₀ • (e.comp L) + (e.comp L) u₀ • e := by
        ext v : 1
        change (forwardGradient R γ T u₀ *ᵥ v) i =
          u₀ i * (H *ᵥ v) i + (H *ᵥ u₀) i * v i
        rw [forwardGradient, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        simp only [Pi.add_apply, Matrix.mulVec_diagonal]
        exact add_comm _ _
      change HasFDerivAt (fun v => e v * (e.comp L) v) (e.comp _) u₀
      rw [hrow]
      exact (e.hasFDerivAt (x := u₀)).mul ((e.comp L).hasFDerivAt (x := u₀))
    have remainder := deriv.isLittleO
    simpa only [affine, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      sub_add_eq_sub_sub] using remainder
  · funext i
    change (1 : ℂ) * (∑ j : Fin Ne, (R * diagonal γ * T.transpose) i j * 1) =
      ∑ s, ∑ j, R i s * γ s * T j s
    simp only [one_mul, mul_one]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
