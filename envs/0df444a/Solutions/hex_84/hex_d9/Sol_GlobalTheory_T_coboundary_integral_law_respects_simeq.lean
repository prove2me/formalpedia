-- Prove2me | solution 1 for GlobalTheory.T.coboundary_integral_law_respects_simeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:20:21.402788+00:00
-- url     : https://prove2.me/submissions/454eca36-7501-49ad-9cb3-f32efb4a611d

import Mathlib
import Definitions.hex_f6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoboundaryIntegralLawRespectsSimeq
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_89.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoboundaryIntegralLawRespectsSimeqStatement
import Theorems.hex_81.hex_85.Thm_GlobalTheory_CobSimeqProof_cobSimeq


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
theorem _root_.solution : Formalism.L2.KerInert.BeCob.CobSimeq := by
  first | exact @GlobalTheory.CobSimeqProof.cobSimeq | exact GlobalTheory.CobSimeqProof.cobSimeq | (intros; apply GlobalTheory.CobSimeqProof.cobSimeq <;> assumption)
end _root_.GlobalTheory.T
