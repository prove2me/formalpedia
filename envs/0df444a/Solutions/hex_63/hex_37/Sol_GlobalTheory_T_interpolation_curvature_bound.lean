-- Prove2me | solution 1 for GlobalTheory.T.interpolation_curvature_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:48.79609+00:00
-- url     : https://prove2.me/submissions/56a6a2b4-c4d4-4b97-adec-b69b049e36da

import Mathlib
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBound
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Definitions.hex_34.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBoundStatement
import Theorems.hex_77.hex_4f.Thm_GlobalTheory_InterpCurv_interpCurvBound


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
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.InterpCurvBound := by
  first | exact @GlobalTheory.InterpCurv.interpCurvBound | exact GlobalTheory.InterpCurv.interpCurvBound | (intros; apply GlobalTheory.InterpCurv.interpCurvBound <;> assumption)
end _root_.GlobalTheory.T
