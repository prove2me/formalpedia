-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UnitDetRoot.unitDetRoot_of_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:32:22.869803+00:00
-- url     : https://prove2.me/submissions/d208062a-a528-496a-bd35-cb45e8c8ec14

import Definitions.hex_10.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_UnitDetRootOf
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_83.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NsmulRelIdxMem
import Definitions.hex_d2.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_DetMemOfEntries
import Definitions.hex_2a.hex_1c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_Partial
import Theorems.hex_81.hex_c1.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_conjLUnit
import Theorems.hex_30.hex_50.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_conjMem
import Theorems.hex_c4.hex_67.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_detInK
import Theorems.hex_02.hex_eb.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_localStd
import Theorems.hex_2c.hex_66.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_normOne
import Theorems.hex_9f.hex_34.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_rootStep
import Theorems.hex_02.hex_9a.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_unitDetRoot_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnitDetRoot
namespace PI.UnitaryGroupMassFormula.UnitDetRoot
theorem _root_.solution (h : GlobalLUnit) : PI.UnitDetRoot :=
  unitDetRoot_of detInK localStd h normOne rootStep conjMem conjLUnit
end PI.UnitaryGroupMassFormula.UnitDetRoot
