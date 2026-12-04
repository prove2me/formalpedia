-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_FourPieces_a__a_PairedBasis_28e2142d182d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:27.394921+00:00
-- url     : https://prove2.me/submissions/1225a083-b7a2-43fe-a0ce-3ebf7b754b23

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates
import Theorems.hex_35.hex_27.Thm_P2M_GroundTheory_Heights__Theta_FourPieces_a_DualEquiv_apply_73e559f6cae6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  TensorProduct Module
open scoped NumberField.AdeleRing SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
variable {K W P₁ P₂ Q₁ Q₂ : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup P₁] [Module K P₁] [AddCommGroup P₂] [Module K P₂]
  [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup Q₂] [Module K Q₂]
  {ω : LinearMap.BilinForm K W}
variable [FiniteDimensional K P₂] [FiniteDimensional K Q₂]
namespace GroundTheory.Heights₂.Theta
namespace FourPieces
theorem _root_.solution (hω : ω.Nondegenerate) (F : FourPieces ω P₁ P₂ Q₁ Q₂) {ξ : K}
    (hξ : ξ ≠ 0) (i j : Fin (finrank K P₂)) :
    F.a₂ (Module.finBasis K P₂ i) (FourPieces.a₂PairedBasis hω F hξ j) = ξ⁻¹ * (if i = j then 1 else 0) := by
  have h : FourPieces.a₂DualEquiv hω F hξ (FourPieces.a₂PairedBasis hω F hξ j) = (Module.finBasis K P₂).dualBasis j := by
    rw [FourPieces.a₂PairedBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]
  have h2 := LinearMap.congr_fun h (Module.finBasis K P₂ i)
  rw [FourPieces.a₂DualEquiv_apply, Basis.dualBasis_apply_self] at h2
  rw [← h2, ← mul_assoc, inv_mul_cancel₀ hξ, one_mul]
end FourPieces
end GroundTheory.Heights₂.Theta
