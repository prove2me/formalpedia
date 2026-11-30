-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_CFlPos_proof_7abe29baf331
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:36.831807+00:00
-- url     : https://prove2.me/submissions/23a34390-4a98-4d71-83c0-95a6991c906d

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_48.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PCFlPos
import Theorems.hex_76.hex_28.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_eq_025607309fe9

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
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace CFlPos
theorem _root_.solution : CFlPos.Statement := fun d =>
  ⟨_, by positivity, degPoly_eq d⟩
end CFlPos
end GroundTheory.Heights₂.Heights.TheoremB
