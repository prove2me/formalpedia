-- Prove2me | solution 1 for GlobalTheory.T.homomorphism_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:13:00.642731+00:00
-- url     : https://prove2.me/submissions/7d467a2b-b9f7-4f0b-8825-509eb6a2df67

import Mathlib
import Definitions.hex_a6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_ad.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismResultStatement
import Theorems.hex_6f.hex_eb.Thm_GlobalTheory_WeilHomGen_homSt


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
theorem _root_.solution : HomSt := by
  first | exact @GlobalTheory.WeilHomGen.homSt | exact GlobalTheory.WeilHomGen.homSt | (intros; apply GlobalTheory.WeilHomGen.homSt <;> assumption)
end _root_.GlobalTheory.T
