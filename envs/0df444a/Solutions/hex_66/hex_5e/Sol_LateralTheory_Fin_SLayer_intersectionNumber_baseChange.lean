-- Prove2me | solution 1 for LateralTheory.Fin.SLayer.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:04:46.926748+00:00
-- url     : https://prove2.me/submissions/9ee7f531-9ba8-467c-b899-8443fcd3748e

import Definitions.hex_94.hex_52.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SLayerCut
import Definitions.hex_27.hex_1e.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSLayer
import Theorems.hex_3e.hex_9d.Thm_LateralTheory_Fin_SLayer_layer_statement_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SLayer
namespace LateralTheory.Fin.SLayer
theorem _root_.solution : UpperTheory.V.ZK.SLayer := layer_statement_holds
end LateralTheory.Fin.SLayer
