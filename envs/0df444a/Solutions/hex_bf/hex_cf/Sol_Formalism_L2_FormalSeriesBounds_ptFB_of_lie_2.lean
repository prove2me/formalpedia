-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.ptFB_of_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:01:43.08849+00:00
-- url     : https://prove2.me/submissions/6f822f01-4c80-4b5a-9ee1-cb6f3c6e77da

import Definitions.hex_d2.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTTop
import Definitions.hex_c2.hex_d8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllStart
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_fa.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjFBTop
import Definitions.hex_79.hex_ef.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFinal
import Theorems.hex_ea.hex_73.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_proj
import Theorems.hex_31.hex_8a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_projFB_of_lie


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
theorem _root_.solution (hLie : RowTiePProj.ProjLieSt) (hStab : HStabFBSt) : PTFBSt :=
  ptFB_of_proj (RowTiePProj.projFB_of_lie hLie) hStab
end Formalism.L2.FormalSeriesBounds
