-- Prove2me | solution 1 for adjointTensorOfSingle_valid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:08:57.234907+00:00
-- url     : https://prove2.me/submissions/15d3db4f-8943-4bdb-ad98-270b6c3e24c6

import Mathlib
import Definitions.hex_54.hex_4d.Def_Formalism_PeriodIntegrals_FockRBlock
import Definitions.hex_f0.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_OkSmulRight
import Definitions.hex_d6.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_FilterConcatWLength
import Definitions.hex_7f.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_MultidegSingle
import Definitions.hex_17.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_NotMemVarsEmbS
import Definitions.hex_71.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_StepMonoFactor
import Definitions.hex_b4.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdjointTensorOfSingleValid
import Theorems.hex_39.hex_7c.Thm_PI_TOW_DegW_stepDeg
import Theorems.hex_aa.hex_33.Thm_PI_TOW_LiftW_stepLift
import Theorems.hex_d5.hex_a9.Thm_PI_TOW_MonoW_stepMonoFactor
import Theorems.hex_0b.hex_93.Thm_PI_TOW_stepPure_of
import Theorems.hex_f5.hex_0e.Thm_PI_TOW_stepSpan
import Theorems.hex_36.hex_87.Thm_PI_TOW_tenOp_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.TenOp :=
  PI.TOW.tenOp_of_steps PI.TOW.DegW.stepDeg
    (PI.TOW.stepPure_of PI.TOW.LiftW.stepLift PI.TOW.MonoW.stepMonoFactor) PI.TOW.stepSpan
