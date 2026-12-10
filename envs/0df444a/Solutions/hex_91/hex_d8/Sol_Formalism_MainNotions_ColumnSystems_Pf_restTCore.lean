-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restTCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T14:18:17.49925+00:00
-- url     : https://prove2.me/submissions/be9e7a23-4012-4a75-a0be-ff878777b5f0

import Definitions.hex_69.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCGlue
import Definitions.hex_8d.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCoreOfNum
import Definitions.hex_00.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCXNum
import Definitions.hex_c3.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestTCore
import Theorems.hex_f0.hex_ed.Thm_Formalism_MainNotions_ColumnSystems_Pf_restNumCore
import Theorems.hex_1a.hex_15.Thm_Formalism_MainNotions_ColumnSystems_Pf_restSegCore_of_num
import Theorems.hex_8b.hex_e4.Thm_Formalism_MainNotions_ColumnSystems_Pf_restTCore_of_seg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : RestTCore := restTCore_of_seg (restSegCore_of_num restNumCore)
end Formalism.MainNotions.ColumnSystems.Pf
