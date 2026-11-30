-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_proof_1c1527002c1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:29:34.364834+00:00
-- url     : https://prove2.me/submissions/d0397f56-9749-430d-83e1-02eaac7a4e58

import Mathlib
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_dd.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagPolyValue
import Theorems.hex_0e.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_add_91648df0f55f
import Theorems.hex_8a.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_mul_7c0e9a882ec1
import Theorems.hex_81.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_intC_b20f9f5db77e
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
theorem _root_.solution : FlagPolynomialValue.Statement := by
  intro K _ ι _ Ω _ y z σ κ A B hAB F
  induction F using MvPolynomial.induction_on with
  | C n =>
    have h := valPoly_intC y z (σ := σ) n
    simp only [aeval_C, map_intCast] at h ⊢
    simpa using h
  | add p q hp hq =>
    rw [map_add, map_add]; exact valPoly_add hp hq
  | mul_X p j hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]; exact valPoly_mul hp (hAB j)
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
