-- Prove2me | solution 1 for GlobalTheory.FlagMeas.CompactAlg.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:57:18.43153+00:00
-- url     : https://prove2.me/submissions/f83f57ba-f4ef-48e7-a5ad-c32c88635b5d

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}
namespace GlobalTheory.FlagMeas.CompactAlg
theorem _root_.solution (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P ∧ (∀ y, P *ᵥ y ∈ W) ∧ (∀ y ∈ W, P *ᵥ y = y) ∧
      P.trace = Module.finrank ℂ W := by
  let e : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let W' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := W.map e.toLinearMap
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.toEuclideanLin.symm W'.starProjection.toLinearMap
  have hP : ∀ y, e (P *ᵥ y) = W'.starProjection (e y) := by
    intro y
    have : Matrix.toEuclideanLin P = W'.starProjection.toLinearMap := LinearEquiv.apply_symm_apply _ _
    exact LinearMap.congr_fun this (e y)
  have h1 : ∀ y, P *ᵥ y ∈ W := by
    intro y
    have : e (P *ᵥ y) ∈ W' := by rw [hP]; exact W'.starProjection_apply_mem _
    obtain ⟨z, hz, h⟩ := this
    rwa [← e.injective h]
  have h2 : ∀ y ∈ W, P *ᵥ y = y := by
    intro y hy
    apply e.injective
    rw [hP]
    exact Submodule.starProjection_eq_self_iff.2 ⟨y, hy, rfl⟩
  refine ⟨P, ?_, h1, h2, ?_⟩
  · apply Matrix.isHermitian_iff_isSymmetric.2
    rw [LinearEquiv.apply_symm_apply]
    exact W'.starProjection_isSymmetric
  · have h : LinearMap.IsProj W (Matrix.toLin' P) := ⟨h1, h2⟩
    rw [← h.trace, Matrix.trace_toLin'_eq]
end GlobalTheory.FlagMeas.CompactAlg
