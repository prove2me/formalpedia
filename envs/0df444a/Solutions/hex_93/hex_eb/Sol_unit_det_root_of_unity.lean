-- Prove2me | solution 1 for unit_det_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:34:19.148067+00:00
-- url     : https://prove2.me/submissions/7acdc918-25ba-4aba-8ce2-5601b4151a9d

import Mathlib
import Definitions.hex_d5.hex_5b.Def_Formalism_PeriodIntegrals_UnitDetRoot
import Definitions.hex_2a.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_Partial
import Definitions.hex_a8.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_GlobFin
import Definitions.hex_8b.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitDetRoot
import Theorems.hex_58.hex_c6.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_globalLUnit
import Theorems.hex_66.hex_22.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_unitDetRoot_of_global


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.UnitDetRoot :=
  PI.UnitaryGroupMassFormula.UnitDetRoot.unitDetRoot_of_global PI.UnitaryGroupMassFormula.UnitDetRoot.globalLUnit
