-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_Gap1Norm_hypotheses_inhabited_7d13088bd0a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:51.974427+00:00
-- url     : https://prove2.me/submissions/2985e18e-8a8c-48ab-9902-30a892e4db5c

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_60.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_zero_mem_KSet_rankTwo_any_066f7ce40144

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace Gap1Norm
theorem _root_.solution :
    (0 : Weight d1) ∈ KSet d1 0 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 10 ∧
      2 * (1 / 10 : ℝ) + etaConstant d1 0 * (1 / 10) ^ 2 ≤ 1 / 2 ∧
      etaConstant d1 0 * (1 / 10 : ℝ) ≤ 1 ∧ etaConstant d1 0 * (1 / 10 : ℝ) ^ 2 ≤ 1 / 2 := by
  refine ⟨zero_mem_KSet_rankTwo_any 1, one_pos, by norm_num, ?_, ?_, ?_⟩ <;> norm_num [etaConstant]
end Gap1Norm
end GroundTheory.Heights₂.Heights.TheoremB
