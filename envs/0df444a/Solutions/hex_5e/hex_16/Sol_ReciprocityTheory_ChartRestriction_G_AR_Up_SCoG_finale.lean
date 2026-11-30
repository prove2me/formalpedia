-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.SCoG.finale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:49:35.803669+00:00
-- url     : https://prove2.me/submissions/3325347b-5c7f-46aa-ba8d-7bc4fb8dad9c

import Mathlib
import Definitions.hex_02.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPfF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.SCoG
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.SCoG
theorem _root_.solution {n N : ℕ} (Dv : Fin (N + 1) → (EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ))
    (t : Fin (n + 1) × Fin (N + 1) → ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → (EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ)) (hM : M.det ≠ 0)
    (key : ∀ ξ, (∀ k, w k ξ = 0) → ξ = 0)
    (hrow : ∀ i, ∑ j, t (i.succ, j) • Dv j = ∑ k, M i k • w k) (den : ℂ) (hden : den ≠ 0) :
    (((EuclideanSpace.equiv (Fin n) ℂ).symm : (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n)).comp
      (ContinuousLinearMap.pi fun i => den⁻¹ • ∑ j, t (i.succ, j) • Dv j)).det ≠ 0 := by
  classical
  set L := (((EuclideanSpace.equiv (Fin n) ℂ).symm : (Fin n → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin n)).comp
      (ContinuousLinearMap.pi fun i => den⁻¹ • ∑ j, t (i.succ, j) • Dv j)) with hL
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    apply key
    have hmv : M.mulVec (fun k => w k ξ) = 0 := by
      funext i
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i) hξ
      simp only [hL, ContinuousLinearMap.comp_apply] at h1
      have h2 : den⁻¹ * (∑ j, t (i.succ, j) • Dv j) ξ = 0 := by simpa using h1
      have h3 := (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hden)
      rw [hrow i] at h3
      simpa [Matrix.mulVec, dotProduct] using h3
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hM hmv)
  have hU : IsUnit (L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot]
    exact hinj
  exact (LinearMap.isUnit_det _ hU).ne_zero
end ReciprocityTheory.ChartRestriction.G.AR.Up.SCoG
