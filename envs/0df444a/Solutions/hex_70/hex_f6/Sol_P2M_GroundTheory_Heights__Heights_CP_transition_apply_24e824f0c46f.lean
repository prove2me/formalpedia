-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_transition_apply_24e824f0c46f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:50:33.355899+00:00
-- url     : https://prove2.me/submissions/750a6dd5-7721-4a2b-88b8-21c2ca75d8a5

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition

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
theorem _root_.solution (i j : Fin (N + 1)) (z : Fin N → ℂ) (k : Fin N) :
    transition i j z k = chartVec i z (j.succAbove k) / chartVec i z j := rfl
end GroundTheory.Heights₂.Heights.CP
