-- Prove2me | solution 1 for PI.ZW.rightOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T11:49:33.184697+00:00
-- url     : https://prove2.me/submissions/8350f356-518c-484c-b547-068a236e6f03

import Definitions.hex_f9.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroWindow_FinsumMemLeFinsumMem
import Definitions.hex_b8.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroWindow_Jensen
import Definitions.hex_be.hex_4d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroWindow_RightOne
import Definitions.hex_f2.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroWindow_Assemble
import Theorems.hex_6b.hex_5a.Thm_PI_ZW_jensenCount
import Theorems.hex_6b.hex_6e.Thm_PI_ZW_rightOne_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.ZW
namespace PI.ZW
theorem _root_.solution : RightOne := rightOne_of jensenCount
end PI.ZW
