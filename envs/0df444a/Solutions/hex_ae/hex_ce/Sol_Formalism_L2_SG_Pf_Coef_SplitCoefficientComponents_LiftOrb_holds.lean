-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.LiftOrb_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:56:38.30319+00:00
-- url     : https://prove2.me/submissions/4b8f409a-0e5e-4f50-be09-f908949e9d03

import Mathlib
import Definitions.hex_0c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CrossOfComp
import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftFin
import Definitions.hex_0e.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CoefDensTh
import Definitions.hex_54.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GaPlusThHolds
import Theorems.hex_3c.hex_bb.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_RF_srLift_holds
import Theorems.hex_49.hex_ad.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_liftOrb_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
open Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution : LiftOrb := liftOrb_of RF.srLift_holds
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
