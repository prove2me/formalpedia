-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.typical_curves_of_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:20:02.753432+00:00
-- url     : https://prove2.me/submissions/6ab6dd4d-454e-4547-b13f-79ff3a9115c5

import Definitions.hex_79.hex_ef.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFinal
import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_0a.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStab
import Definitions.hex_e7.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStabSelf
import Definitions.hex_bc.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTClose
import Theorems.hex_0e.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_hStabFB
import Theorems.hex_bf.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hLie : RowTiePProj.ProjLieSt) : PTFBSt := ptFB_of_lie hLie hStabFB
end Formalism.L2.FormalSeriesBounds
