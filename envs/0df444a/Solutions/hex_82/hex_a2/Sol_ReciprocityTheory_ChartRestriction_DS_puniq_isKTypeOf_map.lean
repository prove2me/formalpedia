-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.puniq_isKTypeOf_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:47:15.060595+00:00
-- url     : https://prove2.me/submissions/3ff94d10-2f39-4da0-b509-b06b1f078684

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_12.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PuniqSmoothAddSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (hU : ∀ g ∈ Formalism.REAL.Kset ε, ∀ x, U (σ₁ g x) = σ₂ g (U x))
    {μ : Fin n → ℝ} {S : Submodule ℂ H₁} (hS : Formalism.MainNotions.S.IsKTypeOf ε σ₁ μ S) :
    Formalism.MainNotions.S.IsKTypeOf ε σ₂ μ (S.map (U.toLinearEquiv : H₁ →ₗ[ℂ] H₂)) := by
  obtain ⟨hfd, hst, hmin, ⟨v, hvS, hv0, hvw⟩, hdom⟩ := hS
  set f : H₁ →ₗ[ℂ] H₂ := (U.toLinearEquiv : H₁ →ₗ[ℂ] H₂) with hf
  have hfU : ∀ x, f x = U x := fun x => rfl
  have hback : ∀ g ∈ Formalism.REAL.Kset ε, ∀ y, σ₁ g (U.symm y) = U.symm (σ₂ g y) := by
    intro g hg y
    apply U.injective
    rw [hU g hg, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have memS : ∀ x, f x ∈ S.map f → x ∈ S := by
    rintro x ⟨y, hy, hxy⟩
    rwa [← U.injective hxy]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · haveI := hfd
    exact (U.toLinearEquiv.submoduleMap S).finiteDimensional
  · rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨σ₁ g x, hst g hg x hx, hU g hg x⟩
  · intro S'' hle hst''
    have hc := hmin (S''.comap f) (fun x hx => memS x (hle hx)) (fun g hg x hx => by
      show f (σ₁ g x) ∈ S''
      rw [hfU, hU g hg]
      exact hst'' g hg _ hx)
    have hsurj : Function.Surjective f := U.surjective
    rcases hc with h | h
    · left
      rw [← Submodule.map_comap_eq_of_surjective hsurj S'', h, Submodule.map_bot]
    · right
      rw [← Submodule.map_comap_eq_of_surjective hsurj S'', h]
  · refine ⟨U v, ⟨v, hvS, rfl⟩, fun h => hv0 (U.injective (by rw [h, map_zero])), fun θ hθ => ?_⟩
    rw [← hU _ hθ, hvw θ hθ, map_smul]
  · intro μ' w hw hw0 hww
    refine hdom μ' (U.symm w) ?_ ?_ ?_
    · obtain ⟨x, hx, rfl⟩ := hw
      rw [hfU, LinearIsometryEquiv.symm_apply_apply]
      exact hx
    · intro h
      apply hw0
      rw [← U.apply_symm_apply w, h, map_zero]
    · intro θ hθ
      rw [hback _ hθ, hww θ hθ, map_smul]
end ReciprocityTheory.ChartRestriction.DS
