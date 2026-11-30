-- Prove2me | solution 1 for minor_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:09:28.32681+00:00
-- url     : https://prove2.me/submissions/fab610a0-8563-4429-a7fc-70663cdffb1c

import Mathlib
import Definitions.hex_d3.hex_0b.Def_Formalism_PeriodIntegrals_WwEval
import Definitions.hex_cd.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionEvaluation_LsumEqOfSubset
import Definitions.hex_e1.hex_fa.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwEval
import Theorems.hex_88.hex_ac.Thm_PI_WwEvalWork_wwEval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.WwEval.WwEval := PI.WwEvalWork.wwEval
