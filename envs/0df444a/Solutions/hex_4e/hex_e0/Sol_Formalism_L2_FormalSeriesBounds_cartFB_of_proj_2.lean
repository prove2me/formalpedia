-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.cartFB_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:01:37.252398+00:00
-- url     : https://prove2.me/submissions/07175769-a32b-4b1a-ba4a-250d9a424ef4

import Definitions.hex_d2.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTTop
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_fa.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFBTop
import Definitions.hex_79.hex_ef.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFinal
import Theorems.hex_f1.hex_d0.Thm_Formalism_L2_FormalSeriesBounds_allStartFB_of_proj
import Theorems.hex_97.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_cartFB_of_start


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
theorem _root_.solution (hP : ProjFBSt) (hStab : HStabFBSt) : CartFBSt :=
  cartFB_of_start (allStartFB_of_proj hP) hStab
end Formalism.L2.FormalSeriesBounds
