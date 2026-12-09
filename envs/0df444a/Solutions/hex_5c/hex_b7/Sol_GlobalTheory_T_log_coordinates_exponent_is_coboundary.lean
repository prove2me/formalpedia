-- Prove2me | solution 1 for GlobalTheory.T.log_coordinates_exponent_is_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:39:16.60114+00:00
-- url     : https://prove2.me/submissions/04c1ea6b-c946-4148-99f2-18863f6f2b66

import Mathlib
import Definitions.hex_3c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogCoordinatesExponentIsCoboundary
import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_e3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogCoordinatesExponentIsCoboundaryStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_47.hex_72.Thm_GlobalTheory_CobExactProof_cobExact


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
theorem _root_.solution : Formalism.L2.KerInert.BeCob.CobExact := by
  first | exact @GlobalTheory.CobExactProof.cobExact | exact GlobalTheory.CobExactProof.cobExact | (intros; apply GlobalTheory.CobExactProof.cobExact <;> assumption)
end _root_.GlobalTheory.T
