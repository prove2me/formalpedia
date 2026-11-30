-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_zero_right_c12cb22f9dc4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:05:41.193584+00:00
-- url     : https://prove2.me/submissions/6b06dccb-c9d6-4043-86c1-e7827a574af8

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_2b.hex_df.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_intVec_zero_f57636bf633b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
namespace GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
theorem _root_.solution (N : ℕ) (u : Fin P.g → ℤ) (w : Fin P.g → ℂ) :
    P.autL N u 0 w = autFactor P.pt P.ch N u w := by
  simp [autL, perFactor, intVec_zero]
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
