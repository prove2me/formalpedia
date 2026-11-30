-- Prove2me | solution 1 for minor_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:11:23.86135+00:00
-- url     : https://prove2.me/submissions/15d3098f-9492-4dbb-96d9-fd10f9832b82

import Mathlib
import Definitions.hex_f3.hex_7c.Def_Formalism_PeriodIntegrals_WwMain
import Definitions.hex_68.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionMinors_InfinitePadicComplex
import Definitions.hex_32.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionMinors_LfunEqOfSubset
import Definitions.hex_0a.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionMinors_SumInjEqSumPairs
import Definitions.hex_8d.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionMinors_DeXCBOf
import Definitions.hex_72.hex_c6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwMain
import Theorems.hex_d5.hex_1e.Thm_PI_WwMainW_cbSorted
import Theorems.hex_d1.hex_9d.Thm_PI_WwMainW_deXCB_of
import Theorems.hex_bb.hex_c1.Thm_PI_WwMainW_evalH
import Theorems.hex_91.hex_e4.Thm_PI_WwMainW_lH
import Theorems.hex_9e.hex_4e.Thm_PI_WwMainW_lLin
import Theorems.hex_6c.hex_0c.Thm_PI_WwMainW_wwMain_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.WwMain.WwMain :=
  PI.WwMainW.wwMain_of PI.WwMainW.evalH PI.WwMainW.lH PI.WwMainW.lLin
    (PI.WwMainW.deXCB_of PI.WwMainW.cbSorted)
