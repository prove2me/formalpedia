-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.orbit_representatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:22:49.34204+00:00
-- url     : https://prove2.me/submissions/4d1fa1db-df3f-47e8-bbf8-1fb4caca3dbd

import Mathlib
import Definitions.hex_53.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepAll
import Definitions.hex_37.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrbitCountSecondStage
import Definitions.hex_da.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OFRepFinal
import Theorems.hex_84.hex_2e.Thm_PI_UnitaryGroupMassFormula_CntFormula_orbitReps_of_stage2
import Theorems.hex_4c.hex_72.Thm_PI_UnitaryGroupMassFormula_CntFormula_orbit_count_second_stage


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution : OrbitReps := orbitReps_of_stage2 orbit_count_second_stage
end PI.UnitaryGroupMassFormula.CntFormula
