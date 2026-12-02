-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UnimodLocStd.keyRep_of_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:48:51.170746+00:00
-- url     : https://prove2.me/submissions/7de0aa7b-56d5-4e25-aa38-a91684506670

import Definitions.hex_ff.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepKey
import Definitions.hex_aa.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepHSmulRight
import Definitions.hex_90.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepKeyRam
import Theorems.hex_45.hex_87.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyStart_of_keyStartRam
import Theorems.hex_3f.hex_70.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_keyRep_of_start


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
theorem _root_.solution (hR : KeyStartRam) : KeyRep := keyRep_of_start (keyStart_of_keyStartRam hR)
end PI.UnitaryGroupMassFormula.UnimodLocStd
