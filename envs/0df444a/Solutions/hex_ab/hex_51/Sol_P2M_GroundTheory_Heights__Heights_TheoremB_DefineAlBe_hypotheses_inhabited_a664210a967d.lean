-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_DefineAlBe_hypotheses_inhabited_a664210a967d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:39.509916+00:00
-- url     : https://prove2.me/submissions/2865e74c-e021-4142-a738-50f352459736

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_a9.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sampleForm_mem_daebc54e9b48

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
namespace DefineAlBe
theorem _root_.solution : (1 : ℝ) ≠ 0 ∧ sampleForm ∈ invForms d1 :=
  ⟨one_ne_zero, sampleForm_mem⟩
end DefineAlBe
end GroundTheory.Heights₂.Heights.TheoremB
