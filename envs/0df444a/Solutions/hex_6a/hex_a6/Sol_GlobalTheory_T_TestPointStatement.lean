-- Prove2me | solution 1 for GlobalTheory.T.TestPointStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:38:49.488806+00:00
-- url     : https://prove2.me/submissions/4d95ba6b-f8b8-4c0d-8ea3-d05d33793b5f

import Mathlib
import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointStatement
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_f7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointStatementStatement
import Theorems.hex_de.hex_83.Thm_GlobalTheory_DetHT_testPtSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.DetHT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : TestPtSt := by
  first | exact @GlobalTheory.DetHT.testPtSt | exact GlobalTheory.DetHT.testPtSt | (intros; apply GlobalTheory.DetHT.testPtSt <;> assumption)
end _root_.GlobalTheory.T
