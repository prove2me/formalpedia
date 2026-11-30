-- Prove2me | solution 1 for flagRelevScalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:08.120278+00:00
-- url     : https://prove2.me/submissions/5f1ad391-2de3-4031-aeaa-59826cb77a00

import Mathlib
import Definitions.hex_4a.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExistsAlt
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
import Definitions.hex_f0.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_Assemble
import Definitions.hex_09.hex_64.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FlagRelevScalar
import Theorems.hex_11.hex_bd.Thm_PI_FRS_coefAdd
import Theorems.hex_43.hex_91.Thm_PI_FRS_coefE
import Theorems.hex_33.hex_65.Thm_PI_FRS_coefLow
import Theorems.hex_c1.hex_07.Thm_PI_FRS_coefSmul
import Theorems.hex_49.hex_54.Thm_PI_FRS_dualExists
import Theorems.hex_e2.hex_02.Thm_PI_FRS_relevScalar_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Algebra K E] : Formalism.L2.SG.IdCell.RelevScalar E K :=
  PI.FRS.relevScalar_of PI.FRS.dualExists PI.FRS.coefAdd PI.FRS.coefSmul PI.FRS.coefE
    PI.FRS.coefLow E K
