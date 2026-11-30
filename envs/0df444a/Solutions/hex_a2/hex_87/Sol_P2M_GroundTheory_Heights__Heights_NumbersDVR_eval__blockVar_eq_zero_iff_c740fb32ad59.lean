-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_eq_zero_iff_c740fb32ad59
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:27.900142+00:00
-- url     : https://prove2.me/submissions/b4a85d46-8939-4552-96c6-a10fdcdde30e

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre
import Theorems.hex_d6.hex_58.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_component_36b74d618c69

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} {R T : Type*} [CommRing R] [CommRing T]
variable {κ : Type*} [CommRing κ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (g : R →+* κ) (c : (Σ k, ι k) → κ) (F : MRing ι R) :
    eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s)) F = 0 ↔
      ∀ b, eval₂ ((C : κ →+* MvPolynomial K κ).comp g) (fun s => X s.1 * C (c s))
        (weightedHomogeneousComponent (blockWeight ι) b F) = 0 := by
  refine ⟨fun h b => by rw [eval₂_blockVar_component, h, coeff_zero, map_zero], fun h => ?_⟩
  ext d
  have := h (Finsupp.equivFunOnFinite d)
  rw [eval₂_blockVar_component, Equiv.symm_apply_apply, monomial_eq_zero] at this
  rw [this, coeff_zero]
end GroundTheory.Heights₂.Heights.NumbersDVR
