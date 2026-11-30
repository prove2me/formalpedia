-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_PolyShiftStep_hypotheses_inhabited_6f35910c5266
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:57.697521+00:00
-- url     : https://prove2.me/submissions/0fd41fdd-4b96-4d4d-874d-b3d3f08a156c

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume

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
namespace PolyShiftStep
theorem _root_.solution :
    (2 : ℤ) ≤ 2 ∧ ‖(0 : Weight d1)‖ ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := by
  refine ⟨le_rfl, by rw [norm_zero]; exact zero_le_one, le_rfl, zero_le_one⟩
end PolyShiftStep
end GroundTheory.Heights₂.Heights.TheoremB
