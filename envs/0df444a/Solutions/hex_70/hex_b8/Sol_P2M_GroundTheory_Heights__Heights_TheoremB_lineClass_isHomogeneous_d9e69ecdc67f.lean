-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_lineClass_isHomogeneous_d9e69ecdc67f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:41:37.363284+00:00
-- url     : https://prove2.me/submissions/015d117c-20a5-4172-8406-9c8c0a771d04

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent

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
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (u : Idx d → ℚ) : (lineClass d u).IsHomogeneous 1 :=
  (IsHomogeneous.sum _ _ _ (fun p _ => isHomogeneous_C_mul_X (u p) p)).neg
end GroundTheory.Heights₂.Heights.TheoremB
