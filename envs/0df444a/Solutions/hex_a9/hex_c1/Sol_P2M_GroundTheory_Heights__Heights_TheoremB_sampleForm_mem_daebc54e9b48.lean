-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_sampleForm_mem_daebc54e9b48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:06:18.417786+00:00
-- url     : https://prove2.me/submissions/3e7f3fc6-d07c-44ce-879b-451656dc62ce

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
theorem _root_.solution : sampleForm ∈ invForms d1 :=
  Submodule.sub_mem _ (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
    (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
end GroundTheory.Heights₂.Heights.TheoremB
