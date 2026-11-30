-- Prove2me | solution 1 for GlobalTheory.RealIwasawa.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:48:33.743751+00:00
-- url     : https://prove2.me/submissions/1e88fb09-b0a1-45f2-abb0-d871e73feea1

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}
namespace GlobalTheory.RealIwasawa
theorem _root_.solution (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P ∧ (∀ y, P *ᵥ y ∈ W) ∧ ∀ y ∈ W, P *ᵥ y = y := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let W' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := W.map e.toLinearMap
  have hU : ∀ y, (Matrix.toEuclideanLin.symm W'.starProjection.toLinearMap) *ᵥ y =
      (W'.starProjection (WithLp.toLp 2 y)).ofLp := fun y => by
    have := Matrix.toLpLin_apply 2 2 (Matrix.toEuclideanLin.symm W'.starProjection.toLinearMap) (WithLp.toLp 2 y)
    rw [LinearEquiv.apply_symm_apply] at this
    exact (congrArg WithLp.ofLp this).symm
  refine ⟨Matrix.toEuclideanLin.symm W'.starProjection.toLinearMap, ?_, fun y => ?_, fun y hy => ?_⟩
  · apply Matrix.isSymmetric_toEuclideanLin_iff.1
    rw [LinearEquiv.apply_symm_apply]
    exact W'.starProjection_isSymmetric
  · obtain ⟨z, hz, hz'⟩ := W'.starProjection_apply_mem (WithLp.toLp 2 y)
    rw [hU, ← hz']; exact hz
  · rw [hU, Submodule.starProjection_eq_self_iff.2 (show WithLp.toLp 2 y ∈ W' from ⟨y, hy, rfl⟩)]
end GlobalTheory.RealIwasawa
