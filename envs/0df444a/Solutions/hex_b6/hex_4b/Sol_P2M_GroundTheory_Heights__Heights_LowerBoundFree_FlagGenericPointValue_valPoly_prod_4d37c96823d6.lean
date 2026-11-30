-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_prod_4d37c96823d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:58:41.704437+00:00
-- url     : https://prove2.me/submissions/644d9c9f-d8f7-4037-844b-8aeb743b5bbd

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
import Theorems.hex_bc.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_mul_4cb3496249be
import Theorems.hex_12.hex_52.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_one_fd6f563e27bd
import Theorems.hex_44.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
import Theorems.hex_e9.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
import Theorems.hex_7c.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inl_d73b63bd641a
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPtR_inr_78ac8ce6e15b
attribute [local simp] P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_stepTw_val_84e514208c45



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
variable {σ : Type}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
theorem _root_.solution {α : Type*} (s : Finset α) {A : α → MvPolynomial σ Ω} {B : α → MvPolynomial σ ℂ}
    (h : ∀ a ∈ s, ValPoly y z (A a) (B a)) : ValPoly y z (∏ a ∈ s, A a) (∏ a ∈ s, B a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valPoly_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact valPoly_mul (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
