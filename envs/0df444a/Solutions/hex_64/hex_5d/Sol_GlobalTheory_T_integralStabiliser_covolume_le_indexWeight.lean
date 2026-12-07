-- Prove2me | solution 1 for GlobalTheory.T.integralStabiliser_covolume_le_indexWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:58.931536+00:00
-- url     : https://prove2.me/submissions/9a779480-8fd4-4ce7-ba8e-93537d6cfb43

import Mathlib
import Definitions.hex_af.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralStabiliserCovolumeLeIndexWeight
import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_22.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralStabiliserCovolumeLeIndexWeightStatement
import Theorems.hex_3c.hex_b6.Thm_GlobalTheory_DegVol_RefCovMul_first
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_TypeAsm_covTC_holds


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
theorem _root_.solution : GlobalTheory.TypeAsm.CovTC := by
  first | exact @GlobalTheory.TypeAsm.covTC_holds | exact GlobalTheory.TypeAsm.covTC_holds | (intros; apply GlobalTheory.TypeAsm.covTC_holds <;> assumption)
end _root_.GlobalTheory.T
