-- Prove2me | solution 2 for Formalism.L2.SG.Pf.PCount.partnerCount_holds_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:46:51.925686+00:00
-- url     : https://prove2.me/submissions/d885dd64-79aa-4312-8b59-fa69ed470515

import Mathlib
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeB
import Definitions.hex_ee.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IntegralClosureRankAndResidueTrdegLe
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_86.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountHoldsAll
import Theorems.hex_af.hex_11.Thm_Formalism_L2_SG_LsDatumA_integralClosureRank_and_residueTrdegLe
import Theorems.hex_cf.hex_a3.Thm_Formalism_L2_SG_Pf_PCount_BI_integralIsomorphism_holds
import Theorems.hex_a9.hex_97.Thm_Formalism_L2_SG_Pf_PCount_intGenP_holds
import Theorems.hex_04.hex_0c.Thm_Formalism_L2_SG_Pf_PCount_partnerCount_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution {D : Formalism.BasicNotions.D7} (Zd : Formalism.L2.SG.TermLoc.LocDat D) : PartnerIsomorphismCount Zd :=
  partnerCount_of_iso Zd (Formalism.L2.SG.LsDatumA.integralClosureRank_and_residueTrdegLe D) (intGenP_holds Zd) BI.integralIsomorphism_holds
end Formalism.L2.SG.Pf.PCount
