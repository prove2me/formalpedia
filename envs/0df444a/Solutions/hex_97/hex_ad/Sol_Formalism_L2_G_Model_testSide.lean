-- Prove2me | solution 1 for Formalism.L2.G.Model.testSide
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:07:32.391147+00:00
-- url     : https://prove2.me/submissions/2f85530d-393a-48c1-8788-8dcbc9055bbc

import Definitions.hex_60.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSide
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Theorems.hex_c2.hex_1d.Thm_Formalism_L2_G_Model_formCore
import Theorems.hex_02.hex_89.Thm_Formalism_L2_G_Model_testSide_of_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
namespace Formalism.L2.G.Model
theorem _root_.solution : Formalism.MainNotions.G.TestSide := testSide_of_core formCore
end Formalism.L2.G.Model
