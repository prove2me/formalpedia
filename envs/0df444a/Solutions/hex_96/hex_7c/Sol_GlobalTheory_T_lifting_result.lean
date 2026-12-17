-- Prove2me | solution 1 for GlobalTheory.T.lifting_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:44:39.639589+00:00
-- url     : https://prove2.me/submissions/2785adfc-d696-42c9-a58f-c177def242fe

import Mathlib
import Definitions.hex_c1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_55.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftingResultStatement
import Theorems.hex_b6.hex_ff.Thm_GlobalTheory_HalfGeo_liftSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HalfGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LiftSt := by
  first | exact @GlobalTheory.HalfGeo.liftSt | exact GlobalTheory.HalfGeo.liftSt | (intros; apply GlobalTheory.HalfGeo.liftSt <;> assumption)
end _root_.GlobalTheory.T
