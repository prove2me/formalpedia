-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UJClassMass.lattice_modification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:46:46.071238+00:00
-- url     : https://prove2.me/submissions/50fa19a1-04ac-48e3-84a9-b065e52e7369

import Definitions.hex_cc.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LsLat
import Definitions.hex_d7.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LSLocA
import Definitions.hex_1b.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PLatStep
import Theorems.hex_f4.hex_0a.Thm_PI_UnitaryGroupMassFormula_UJClassMass_latStep_of_parts
import Theorems.hex_a6.hex_a4.Thm_PI_UnitaryGroupMassFormula_UJClassMass_lsLat
import Theorems.hex_45.hex_57.Thm_PI_UnitaryGroupMassFormula_UJClassMass_lsLoc
import Theorems.hex_6b.hex_ea.Thm_PI_UnitaryGroupMassFormula_UJClassMass_lsOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
namespace PI.UnitaryGroupMassFormula.UJClassMass
theorem _root_.solution : LatStep := latStep_of_parts lsLat lsOne lsLoc
end PI.UnitaryGroupMassFormula.UJClassMass
