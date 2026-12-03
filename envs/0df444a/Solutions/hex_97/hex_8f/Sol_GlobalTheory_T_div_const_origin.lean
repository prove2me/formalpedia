-- Prove2me | solution 1 for GlobalTheory.T.div_const_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:05:24.522009+00:00
-- url     : https://prove2.me/submissions/93fe45c9-4724-414e-8ac0-2158d4b6a191

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOrigin
import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstOriginStatement
import Theorems.hex_d7.hex_4d.Thm_GlobalTheory_VertUnits_divConstOrigin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.VertUnits.DivConstOrigin := by
  first | (exact @GlobalTheory.VertUnits.divConstOrigin) | (exact GlobalTheory.VertUnits.divConstOrigin) | (intros; apply GlobalTheory.VertUnits.divConstOrigin <;> assumption)
end _root_.GlobalTheory.T
