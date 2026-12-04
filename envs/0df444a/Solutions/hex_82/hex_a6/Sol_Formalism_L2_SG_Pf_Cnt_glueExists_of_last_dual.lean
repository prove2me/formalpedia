-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.glueExists_of_last_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:38.739209+00:00
-- url     : https://prove2.me/submissions/625d3e16-3c63-4129-9b62-5becec95c281

import Mathlib
import Definitions.hex_ad.hex_f4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfBasis
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_83.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FamilyGramHolds
import Definitions.hex_9a.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LinearIndependentOrth
import Definitions.hex_05.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingVectorsExist
import Definitions.hex_09.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LastRescaleOf
import Definitions.hex_de.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfLastDual
import Theorems.hex_76.hex_d3.Thm_Formalism_L2_SG_Pf_GluingBases_glueVecs_of_last
import Theorems.hex_db.hex_70.Thm_Formalism_L2_SG_Pf_Cnt_glueExists_of_fam
import Theorems.hex_73.hex_b2.Thm_Formalism_L2_SG_Pf_Cnt_jordan_splitting_exists
import Theorems.hex_05.hex_a6.Thm_Formalism_L2_SG_Pf_GluingBases_family_gram_holds
import Theorems.hex_53.hex_f4.Thm_Formalism_L2_SG_Pf_GluingBases_family_top_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution (hL : Formalism.L2.SG.Pf.GluingBases.LastUnit) (hD : Formalism.L2.SG.Pf.GluingBases.FamDual) :
    GlueExists :=
  glueExists_of_fam jordan_splitting_exists (Formalism.L2.SG.Pf.GluingBases.glueVecs_of_last hL)
    Formalism.L2.SG.Pf.GluingBases.family_top_holds Formalism.L2.SG.Pf.GluingBases.family_gram_holds hD
end Formalism.L2.SG.Pf.Cnt
