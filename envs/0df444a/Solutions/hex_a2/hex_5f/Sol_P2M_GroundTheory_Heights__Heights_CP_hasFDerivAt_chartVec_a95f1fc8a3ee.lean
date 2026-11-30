-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_chartVec_a95f1fc8a3ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:22:38.751229+00:00
-- url     : https://prove2.me/submissions/3efd96cc-d7a5-49b7-bad1-59cdfd730bf1

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Theorems.hex_d9.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_CP_chartVec_eq_add_fb6b899c4445

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (i : Fin (N + 1)) (z : Fin N → ℂ) :
    HasFDerivAt (chartVec (N := N) i) (liftCLM i) z := by
  have h : chartVec (N := N) i = fun w => chartVec i 0 + liftCLM i w := by
    funext w; exact chartVec_eq_add i w
  rw [h]
  exact (liftCLM i).hasFDerivAt.const_add _
end GroundTheory.Heights₂.Heights.CP
