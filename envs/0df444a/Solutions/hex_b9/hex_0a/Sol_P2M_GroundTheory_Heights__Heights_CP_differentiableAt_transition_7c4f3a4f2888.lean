-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_differentiableAt_transition_7c4f3a4f2888
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:14.23083+00:00
-- url     : https://prove2.me/submissions/dcf8dfd5-00da-4e37-ad9b-111dd5092720

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
import Theorems.hex_62.hex_25.Thm_P2M_GroundTheory_Heights__Heights_CP_hasFDerivAt_transition_26c6519e9075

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
theorem _root_.solution (i j : Fin (N + 1)) {z : Fin N → ℂ}
    (hz : chartVec i z j ≠ 0) : DifferentiableAt ℂ (transition i j) z :=
  (hasFDerivAt_transition i j hz).differentiableAt
end GroundTheory.Heights₂.Heights.CP
