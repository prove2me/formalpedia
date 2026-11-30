-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_lineF_isHomogeneous_4df32a0fccba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:32.368853+00:00
-- url     : https://prove2.me/submissions/4d8c5f8f-cfd2-4f38-82fd-fa71a6680dc6

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_99.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsHomDecomp
import Definitions.hex_78.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_RecordEigenInputs
import Definitions.hex_09.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_LineFIsHomogeneous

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
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution {d : IndexData} (u : Idx d → ℚ) :
    (lineF d u).IsHomogeneous (d.D + 1) := by
  have h1 : (lineClass d u).IsHomogeneous 1 := by
    unfold lineClass lamDotX
    refine IsHomogeneous.neg ?_
    exact IsHomogeneous.sum _ _ _ (fun p _ => isHomogeneous_C_mul_X (u p) p)
  have := h1.pow (d.D + 1)
  simpa [lineF] using this
end GroundTheory.Heights₂.Heights.TheoremB
