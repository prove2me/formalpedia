-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.typical_curves_of_lie
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:37:32.780442+00:00
-- url     : https://prove2.me/submissions/29bb155d-ffc3-4fbc-b930-8a6c1684b05e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_79.hex_ef.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFinal
import Definitions.hex_5b.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelfEx
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_0a.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStab
import Definitions.hex_e7.hex_6e.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStabSelf
import Definitions.hex_bc.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTClose
import Theorems.hex_bf.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_lie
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
theorem solution (hLie : RowTiePProj.ProjLieSt) : PTFBSt := by
  exact ptFB_of_lie hLie hStabFB
