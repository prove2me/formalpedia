-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_totOn_apply_1282bd578625
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:41:47.596366+00:00
-- url     : https://prove2.me/submissions/6f82d4b0-80d2-4dd7-9d00-8c53f3fa3ab3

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
theorem _root_.solution (τ : Fin d.f) (F : topSpace d) : totOn d τ F = totalFl d τ F := rfl
end GroundTheory.Heights₂.Heights.TheoremB
