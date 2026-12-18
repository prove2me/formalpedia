-- Prove2me | solution 1 for GlobalTheory.T.convergence_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:56:28.468485+00:00
-- url     : https://prove2.me/submissions/8c1b4280-8d95-4c9e-aa21-88125449ae24

import Mathlib
import Definitions.hex_69.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvergenceResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvergenceResultStatement
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_HalfGeo_convSt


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
theorem _root_.solution : ConvSt := by
  first | exact @GlobalTheory.HalfGeo.convSt | exact GlobalTheory.HalfGeo.convSt | (intros; apply GlobalTheory.HalfGeo.convSt <;> assumption)
end _root_.GlobalTheory.T
