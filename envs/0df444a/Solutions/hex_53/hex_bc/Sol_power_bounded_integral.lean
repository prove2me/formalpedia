-- Prove2me | solution 1 for power_bounded_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:16:45.664466+00:00
-- url     : https://prove2.me/submissions/a460cd42-542d-49fa-bb36-5758fee47cca

import Mathlib
import Definitions.hex_28.hex_e5.Def_Formalism_PeriodIntegrals_PowBddInt
import Definitions.hex_c6.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerBoundedIntegrality_Imports
import Definitions.hex_ac.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerBoundedIntegrality_EvalIntMapEqZero
import Definitions.hex_46.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PowBddInt
import Theorems.hex_94.hex_04.Thm_PI_PowBddIntWork_powBddInt_of
import Theorems.hex_fb.hex_5e.Thm_PI_PowBddIntWork_stepA
import Theorems.hex_f3.hex_bf.Thm_PI_PowBddIntWork_stepB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.PowBddInt :=
  PI.PowBddIntWork.powBddInt_of PI.PowBddIntWork.stepA PI.PowBddIntWork.stepB
