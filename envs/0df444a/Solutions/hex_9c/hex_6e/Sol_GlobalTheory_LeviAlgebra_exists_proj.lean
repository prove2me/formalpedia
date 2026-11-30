-- Prove2me | solution 1 for GlobalTheory.LeviAlgebra.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:19:13.46839+00:00
-- url     : https://prove2.me/submissions/08cd225a-f8de-41d7-a3d5-213092259f8c

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.LeviAlgebra
variable {n : ℕ}
namespace GlobalTheory.LeviAlgebra
theorem _root_.solution (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, Pᴴ = P ∧ (∀ y, P *ᵥ y ∈ W) ∧ ∀ y ∈ W, P *ᵥ y = y := by
  let W' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := W.comap (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap
  let T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := W'.starProjection.toLinearMap
  have hT : ∀ y : Fin n → ℂ, (Matrix.toEuclideanLin.symm T) *ᵥ y = (T (WithLp.toLp 2 y)).ofLp := by
    intro y
    conv_rhs => rw [← Matrix.toEuclideanLin.apply_symm_apply T]
    rfl
  refine ⟨Matrix.toEuclideanLin.symm T, ?_, fun y => ?_, fun y hy => ?_⟩
  · apply Matrix.isSymmetric_toEuclideanLin_iff.1
    rw [LinearEquiv.apply_symm_apply]
    exact W'.starProjection_isSymmetric
  · rw [hT]
    exact W'.starProjection_apply_mem (WithLp.toLp 2 y)
  · rw [hT]
    have : T (WithLp.toLp 2 y) = WithLp.toLp 2 y := Submodule.starProjection_eq_self_iff.2 hy
    rw [this]
end GlobalTheory.LeviAlgebra
