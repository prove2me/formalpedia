-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcReal.JX.NOf.nOfib_of_dict_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:57.18115+00:00
-- url     : https://prove2.me/submissions/6cce203f-58a4-454b-a47a-1364322eee53

import Mathlib
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
import Definitions.hex_7c.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibRat
import Definitions.hex_29.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibPl
import Definitions.hex_8e.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_InvMulOfUnitri
import Definitions.hex_3e.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatF
import Definitions.hex_a4.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibLatB
import Definitions.hex_0a.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibOnto
import Definitions.hex_1e.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAsm
import Theorems.hex_f3.hex_12.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_nofib_of_rest
import Theorems.hex_70.hex_29.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Ex_dictEx_holds
import Theorems.hex_35.hex_6f.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_dictLatF_holds
import Theorems.hex_82.hex_15.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_dictLat_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution (hB : DictLatB) (hF : FibQ) (hO : FibOnto) : NOfib := by
  have hLF : DictLatF := by first | exact @dictLatF_proof | exact @dictLatF_holds | exact @dictLatF_proved | exact @dictLatF | exact @DictLatF_holds | exact @dictLatF_of
  have hL : DictLat := @dictLat_of hLF hB
  have hE : DictEx := @Ex.dictEx_holds
  exact @nofib_of_rest hL hE hF hO
end Formalism.L2.SG.Pf.NcReal.JX.NOf
