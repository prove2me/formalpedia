-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UnimodLocStd.keyStart_of_keyStartRam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:48:01.770721+00:00
-- url     : https://prove2.me/submissions/f1745525-b6dd-4c83-8567-bee04356af98

import Definitions.hex_ff.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepKey
import Definitions.hex_aa.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepHSmulRight
import Definitions.hex_90.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepKeyRam
import Theorems.hex_60.hex_64.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyStart_of_ram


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
theorem _root_.solution (hR : KeyStartRam) : KeyStart := keyStart_of_ram hR
end PI.UnitaryGroupMassFormula.UnimodLocStd
