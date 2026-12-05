-- Prove2me | solution 1 for GlobalTheory.T.termsOverRow_compatible
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:26:06.077901+00:00
-- url     : https://prove2.me/submissions/fed3741c-7887-4cb4-ad00-38e561986e9a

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
theorem solution : GlobalTheory.TypeAsm.CompatC := by
  first | exact @GlobalTheory.TypeAsm.CompatPf.compatC | exact GlobalTheory.TypeAsm.CompatPf.compatC | (intros; apply GlobalTheory.TypeAsm.CompatPf.compatC <;> assumption)
