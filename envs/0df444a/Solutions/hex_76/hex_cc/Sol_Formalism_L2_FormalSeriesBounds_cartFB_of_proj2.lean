-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.cartFB_of_proj2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:00:39.183658+00:00
-- url     : https://prove2.me/submissions/82038d81-25fd-4644-a64a-5c23a6b08857

import Definitions.hex_79.hex_ef.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFinal
import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_0a.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStab
import Definitions.hex_e7.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStabSelf
import Definitions.hex_bc.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTClose
import Theorems.hex_4e.hex_e0.Thm_Formalism_L2_FormalSeriesBounds_cartFB_of_proj
import Theorems.hex_0e.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_hStabFB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
theorem solution (hP : ProjFBSt) : CartFBSt := by
  exact cartFB_of_proj hP hStabFB
