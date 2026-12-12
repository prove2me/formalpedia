-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.clause1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:05:48.751593+00:00
-- url     : https://prove2.me/submissions/0d4b9063-a7db-4c49-b2f0-ba554355ddce

import Definitions.hex_f6.hex_6a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SymmetricPowerMatrix
import Definitions.hex_28.hex_d2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_GrowthOfBasic
import Definitions.hex_12.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_KSpanFinB
import Definitions.hex_51.hex_6d.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraThirdIndefiniteUnitary
import Definitions.hex_59.hex_fa.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LocalPointData
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Theorems.hex_5e.hex_8b.Thm_CompanionTheory_D_gk_HC_uIrr
import Theorems.hex_f0.hex_d6.Thm_CompanionTheory_D_gk_HC_uAdm
import Theorems.hex_08.hex_fc.Thm_CompanionTheory_D_gk_HC_K_finite_smooth_vectors
import Theorems.hex_f7.hex_e4.Thm_CompanionTheory_D_gk_HC_clause1_of
import Theorems.hex_d4.hex_af.Thm_CompanionTheory_D_gk_HC_integral_weights


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
namespace CompanionTheory.D.gk.HC
theorem _root_.solution : Clause1 := clause1_of K_finite_smooth_vectors integral_weights uIrr uAdm
end CompanionTheory.D.gk.HC
