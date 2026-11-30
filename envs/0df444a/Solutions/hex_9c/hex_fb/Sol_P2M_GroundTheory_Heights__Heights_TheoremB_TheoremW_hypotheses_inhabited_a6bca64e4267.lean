-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_TheoremW_hypotheses_inhabited_a6bca64e4267
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:16.268994+00:00
-- url     : https://prove2.me/submissions/ad9e1e34-618e-4a31-9383-823fe4b5bc44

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
namespace TheoremW
theorem _root_.solution : (0 : ℚ) < 1 ∧ (1 : ℚ) ≤ 1 := ⟨one_pos, le_rfl⟩
end TheoremW
end GroundTheory.Heights₂.Heights.TheoremB
