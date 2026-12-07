-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UJClassMass.uJClassMass_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:48:19.395546+00:00
-- url     : https://prove2.me/submissions/3d41a0ef-baaa-4518-beb7-81aa582d2162

import Definitions.hex_5f.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PPatchF
import Definitions.hex_1b.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PLatStep
import Definitions.hex_16.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfOpen
import Definitions.hex_03.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfHerm
import Theorems.hex_13.hex_de.Thm_P2M_PI_UnitaryGroupMassFormula_UJClassMass_surjStep_of_herm__cff2303fdf32
import Theorems.hex_9a.hex_7b.Thm_PI_UnitaryGroupMassFormula_UJClassMass_lattice_modification
import Theorems.hex_89.hex_9a.Thm_PI_UnitaryGroupMassFormula_UJClassMass_uJClassMass_of_open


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
theorem _root_.solution (hH : HermApprox) : PI.UJClassMass2.UJClassMass :=
  uJClassMass_of_open lattice_modification (surjStep_of_herm' hH)
end PI.UnitaryGroupMassFormula.UJClassMass
