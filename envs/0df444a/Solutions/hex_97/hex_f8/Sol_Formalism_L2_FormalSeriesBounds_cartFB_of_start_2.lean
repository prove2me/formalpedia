-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.cartFB_of_start
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:33:45.947303+00:00
-- url     : https://prove2.me/submissions/839f727d-b0bb-4989-85cc-13cee8c355a5

import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_d2.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTTop
import Theorems.hex_a9.hex_3f.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_start3
import Theorems.hex_d0.hex_27.Thm_Formalism_L2_FormalSeriesBounds_cartesian_of_germs
import Theorems.hex_90.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_germIAll_holds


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
theorem _root_.solution (hS : AllStartFBSt) (hStab : HStabFBSt) : CartFBSt :=
  cartesian_of_germs (ptFB_of_start3 hS hStab) germIAll_holds hStab
end Formalism.L2.FormalSeriesBounds
