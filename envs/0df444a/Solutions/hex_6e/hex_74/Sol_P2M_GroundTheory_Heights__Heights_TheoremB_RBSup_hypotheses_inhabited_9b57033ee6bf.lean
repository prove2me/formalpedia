-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_RBSup_hypotheses_inhabited_9b57033ee6bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:48.108021+00:00
-- url     : https://prove2.me/submissions/6163397a-3101-4831-8fe8-cc0a1da1836c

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
namespace RBSup
theorem _root_.solution :
    (1 : Equiv.Perm (Idx d1)) ∈ weylL d1 ∧
      ∀ (τ : Fin d1.f) (a b : Fin d1.N), IsCross d1 a b →
        ∃ σ ∈ weylL d1, (fun τ (_ _ : Fin d1.N) => KSet d1 τ (quarterInverseN d1)) τ a b =
          permAct d1 σ '' KSet d1 τ (quarterInverseN d1) := by
  have h1 : permAct d1 (1 : Equiv.Perm (Idx d1)) = id := by
    funext lam p; rfl
  refine ⟨Subgroup.one_mem _, fun τ a b _ => ⟨1, Subgroup.one_mem _, ?_⟩⟩
  rw [h1, Set.image_id]
end RBSup
end GroundTheory.Heights₂.Heights.TheoremB
