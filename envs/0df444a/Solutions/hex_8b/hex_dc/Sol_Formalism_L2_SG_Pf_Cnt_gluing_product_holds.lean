-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.gluing_product_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:23:59.495476+00:00
-- url     : https://prove2.me/submissions/b233f566-476d-4acf-b733-5caf9f79e950

import Definitions.hex_fe.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueProdOfIso
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_c7.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanInvariantsHolds
import Definitions.hex_33.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanIsometryHolds
import Definitions.hex_dd.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalGluingHolds
import Definitions.hex_dc.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingProductHolds
import Theorems.hex_cb.hex_48.Thm_Formalism_L2_SG_Pf_Cnt_glueProd_of
import Theorems.hex_9e.hex_ca.Thm_Formalism_L2_SG_Pf_Cnt_jordan_invariants_holds
import Theorems.hex_b3.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_jordan_isometry_holds
import Theorems.hex_73.hex_b2.Thm_Formalism_L2_SG_Pf_Cnt_jordan_splitting_exists
import Theorems.hex_cc.hex_17.Thm_Formalism_L2_SG_Pf_Cnt_local_gluing_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : GlueProd :=
  glueProd_of jordan_splitting_exists jordan_invariants_holds jordan_isometry_holds local_gluing_holds
end Formalism.L2.SG.Pf.Cnt
