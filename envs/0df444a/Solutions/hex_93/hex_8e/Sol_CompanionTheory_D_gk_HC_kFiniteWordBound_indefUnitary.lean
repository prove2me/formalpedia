-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.kFiniteWordBound_indefUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:43:31.338621+00:00
-- url     : https://prove2.me/submissions/4189912f-189d-492b-9841-2c79f466782a

import Definitions.hex_b9.hex_e2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CasimirRealScalar
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Definitions.hex_f6.hex_6a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SymmetricPowerMatrix
import Theorems.hex_11.hex_83.Thm_CompanionTheory_D_gk_HC_casimirActsByScalar_indefUnitary
import Theorems.hex_c9.hex_df.Thm_CompanionTheory_D_gk_HC_wordBd_of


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
theorem _root_.solution : WordBd := wordBd_of casimirActsByScalar_indefUnitary
end CompanionTheory.D.gk.HC
