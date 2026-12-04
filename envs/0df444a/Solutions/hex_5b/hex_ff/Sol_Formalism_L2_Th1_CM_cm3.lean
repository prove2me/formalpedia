-- Prove2me | solution 1 for Formalism.L2.Th1.CM.cm3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:57:31.127285+00:00
-- url     : https://prove2.me/submissions/8c3140ed-a230-480e-860d-c8e8c7ec3644

import Definitions.hex_f8.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CM4
import Definitions.hex_44.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_IsIntegralOfRoot
import Definitions.hex_4e.hex_02.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorStatus
import Definitions.hex_86.hex_a4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgStatus
import Definitions.hex_1e.hex_01.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CmAllOf
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Theorems.hex_7e.hex_21.Thm_ReciprocityTheory_ChartRestriction_L1_cmIntegralityThree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.CM
namespace Formalism.L2.Th1.CM
theorem _root_.solution : CM3 := ReciprocityTheory.ChartRestriction.L1.cmIntegralityThree
end Formalism.L2.Th1.CM
