-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.stmtNumE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:44:05.864601+00:00
-- url     : https://prove2.me/submissions/2102e31d-1384-4631-bfd0-47b7cb6e9c7c

import Definitions.hex_25.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceLinearCombinationLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Definitions.hex_ad.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StmtNumFEx
import Theorems.hex_81.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_size
import Theorems.hex_64.hex_bd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_numericalComparisonUniform_of_size


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : Formalism.MainNotions.FormalGroupSystem.NumericalComparisonUniform := numericalComparisonUniform_of_size nd_size
end Formalism.MainNotions.FormalGroupSystem.Pf
