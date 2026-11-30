-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.glueLoc_of_fibCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:24.777951+00:00
-- url     : https://prove2.me/submissions/6821bcda-dca1-40a3-9550-e3475fb51e89

import Mathlib
import Definitions.hex_da.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_BigLineBundleMoriwaki
import Definitions.hex_0c.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ProjectionIntoHolds
import Definitions.hex_35.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RieszHermitianHolds
import Definitions.hex_d2.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SummandLocalization
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueLocOfFibCount
import Theorems.hex_fb.hex_85.Thm_Formalism_L2_SG_Pf_Cnt_glueLoc_of
import Theorems.hex_48.hex_fa.Thm_Formalism_L2_SG_Pf_G6_projOnto_of
import Theorems.hex_ac.hex_31.Thm_Formalism_L2_SG_Pf_G6_projection_into_holds
import Theorems.hex_c8.hex_75.Thm_Formalism_L2_SG_Pf_G6_riesz_hermitian_holds
import Theorems.hex_7d.hex_26.Thm_Formalism_L2_SG_Pf_G6_summand_localization
import Theorems.hex_f9.hex_77.Thm_UpperTheory_Reformulated_B_SummandLocalization_summand_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.L2.SG.Pf.G6
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution (hn : FibCount) : GlueLoc :=
  glueLoc_of projection_into_holds (projOnto_of summand_localization riesz_hermitian_holds) hn
end Formalism.L2.SG.Pf.Cnt
