-- Prove2me | solution 2 for GlobalTheory.T.termsOverRow_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:18:59.915883+00:00
-- url     : https://prove2.me/submissions/021bb2c1-96fe-4c0e-809d-81ffeb4b51c6

import Mathlib
import Definitions.hex_92.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOverRowCompatible
import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_8e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsOverRowCompatibleStatement
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_TypeAsm_CompatPf_compatC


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
theorem _root_.solution : GlobalTheory.TypeAsm.CompatC := by
  first | exact @GlobalTheory.TypeAsm.CompatPf.compatC | exact GlobalTheory.TypeAsm.CompatPf.compatC | (intros; apply GlobalTheory.TypeAsm.CompatPf.compatC <;> assumption)
end _root_.GlobalTheory.T
