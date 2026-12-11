-- Prove2me | solution 1 for GlobalTheory.T.discreteSeriesCoef_pointwiseBound_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T04:59:13.407492+00:00
-- url     : https://prove2.me/submissions/6612e377-d643-4dad-be13-d528ebc94581

import Mathlib
import Definitions.hex_12.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefPointwiseBoundUnconditional
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefPointwiseBoundUnconditionalStatement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_0c.hex_14.Thm_GlobalTheory_CompanionTheory_WedgeEmb_first
import Theorems.hex_3d.hex_c9.Thm_GlobalTheory_discreteSeriesCoef_pointwiseBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ThmBpDS := by
  first | exact @GlobalTheory.discreteSeriesCoef_pointwiseBound | exact GlobalTheory.discreteSeriesCoef_pointwiseBound | (intros; apply GlobalTheory.discreteSeriesCoef_pointwiseBound <;> assumption)
end _root_.GlobalTheory.T
