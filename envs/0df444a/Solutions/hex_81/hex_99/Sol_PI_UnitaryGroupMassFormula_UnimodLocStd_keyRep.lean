-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UnimodLocStd.keyRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:50:21.537937+00:00
-- url     : https://prove2.me/submissions/b8df0571-4948-46c3-af48-222529712f1d

import Definitions.hex_90.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepKeyRam
import Definitions.hex_9b.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepRamAsm
import Definitions.hex_fe.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_UnitVecRam
import Definitions.hex_73.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepAll
import Theorems.hex_72.hex_26.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyRep_of_ram
import Theorems.hex_9e.hex_84.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyStartRam_of_unit
import Theorems.hex_3e.hex_bc.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_unitVecRam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
namespace PI.UnitaryGroupMassFormula.UnimodLocStd
theorem _root_.solution : KeyRep := keyRep_of_ram (keyStartRam_of_unit unitVecRam)
end PI.UnitaryGroupMassFormula.UnimodLocStd
