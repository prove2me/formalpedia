-- Prove2me | solution 1 for Formalism.L2.Th1.F2.th0Ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:03:50.048706+00:00
-- url     : https://prove2.me/submissions/5301ee68-c90f-401f-a9aa-33c8bf5d49a8

import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
import Definitions.hex_b4.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_BottomNotUniqueHolds
import Definitions.hex_3b.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsInitialThetaValue
import Theorems.hex_4a.hex_23.Thm_Formalism_L2_Th1_F2_theta_zero_exists_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
namespace Formalism.L2.Th1.F2
theorem _root_.solution : ThetaZeroExistence := theta_zero_exists_holds
end Formalism.L2.Th1.F2
