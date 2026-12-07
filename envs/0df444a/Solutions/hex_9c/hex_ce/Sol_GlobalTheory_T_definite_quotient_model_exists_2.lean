-- Prove2me | solution 2 for GlobalTheory.T.definite_quotient_model_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:40.40286+00:00
-- url     : https://prove2.me/submissions/e6c79ca4-193c-484f-b799-c6c6b9aa4cdb

import Mathlib
import Definitions.hex_3e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientModelExists
import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_aa.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteQuotientModelExistsStatement
import Theorems.hex_a3.hex_30.Thm_GlobalTheory_TypeAsm_embC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.TypeAsm.EmbC := by
  first | exact @GlobalTheory.TypeAsm.embC | exact GlobalTheory.TypeAsm.embC | (intros; apply GlobalTheory.TypeAsm.embC <;> assumption)
end _root_.GlobalTheory.T
