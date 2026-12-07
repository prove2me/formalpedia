-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.ptFB_of_start3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:10:54.492137+00:00
-- url     : https://prove2.me/submissions/05bfa60b-fbfb-4951-824e-ca4d05edc9c9

import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_d2.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTTop
import Theorems.hex_07.hex_55.Thm_Formalism_L2_FormalSeriesBounds_OAct_oActTySt_holds
import Theorems.hex_dd.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_start2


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
theorem _root_.solution (hS : AllStartFBSt) (hStab : HStabFBSt) : PTFBSt :=
  ptFB_of_start2 hS OAct.oActTySt_holds hStab
end Formalism.L2.FormalSeriesBounds
