-- Prove2me | solution 1 for GlobalTheory.T.extension_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:43:16.844478+00:00
-- url     : https://prove2.me/submissions/c3312025-e342-4779-90c3-103c03940dd5

import Mathlib
import Definitions.hex_90.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_43.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionResultStatement
import Theorems.hex_69.hex_6c.Thm_GlobalTheory_HalfGeo_extSt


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
theorem _root_.solution : ExtSt := by
  first | exact @GlobalTheory.HalfGeo.extSt | exact GlobalTheory.HalfGeo.extSt | (intros; apply GlobalTheory.HalfGeo.extSt <;> assumption)
end _root_.GlobalTheory.T
