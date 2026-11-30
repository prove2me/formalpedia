-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_zero_mem_KSet_rankTwo_any_066f7ce40144
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:13:37.95941+00:00
-- url     : https://prove2.me/submissions/b984ed7a-3441-4523-b986-953cb5e7b2de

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
theorem _root_.solution (c0 : ℝ) : (0 : Weight d1) ∈ KSet d1 0 c0 := by
  refine ⟨by rw [norm_zero]; norm_num, by simp [gap], ?_, ?_⟩
  · intro τ hτ
    exact absurd (Subsingleton.elim τ 0) hτ
  · rintro τ a b ⟨hab, hbj⟩
    exfalso
    have hb : b.val < 2 := b.isLt
    have hbj' : b.val ≠ 1 := hbj
    omega
end GroundTheory.Heights₂.Heights.TheoremB
