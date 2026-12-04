-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibQ.intM_map_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:46:19.610662+00:00
-- url     : https://prove2.me/submissions/1b06b1b7-c26d-44dc-8af2-b3c640997114

import Mathlib
import Definitions.hex_63.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemROf
import Definitions.hex_2f.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntMTranspose
import Theorems.hex_74.hex_14.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_cj_mem_O
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_f4.hex_3d.Thm_PI_LocCntLat_GC_cj_mem_O
import Theorems.hex_7c.hex_61.Thm_PI_LocHerm_SlopeTestRemainingChoices_cj_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups PI.PairValDefs PI.NRCW IsDedekindDomain
  Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D) (g : Formalism.MainNotions.S.Loc.SplitG (Z.M p).L)
namespace Formalism.L2.SG.Pf.FibQ
theorem _root_.solution {X : Formalism.L2.SG.LsDatumB.MatP D p} (hX : IntM Z p X) : IntM Z p (X.map (Z.M p).L.cj) := fun i j =>
  PI.LocCntLat.GC.cj_mem_O _ (hX i j)
end Formalism.L2.SG.Pf.FibQ
