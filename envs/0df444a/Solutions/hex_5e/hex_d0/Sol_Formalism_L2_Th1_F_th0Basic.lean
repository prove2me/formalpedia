-- Prove2me | solution 1 for Formalism.L2.Th1.F.th0Basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T05:54:54.400691+00:00
-- url     : https://prove2.me/submissions/bca44e70-f74b-48c0-b199-b17bcf638585

import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_SigmaLogDeriv2
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_ab.hex_18.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_OperatorUComm
import Definitions.hex_d9.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_SgStar
import Definitions.hex_9e.hex_c7.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HermHalfRight
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Th1_F_altEInt
import Theorems.hex_11.hex_db.Thm_Formalism_L2_Th1_F_sgStarQuasi
import Theorems.hex_dd.hex_e7.Thm_Formalism_L2_Th1_F_sgStarBasic
import Theorems.hex_d0.hex_89.Thm_Formalism_L2_Th1_F_th0Basic_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
namespace Formalism.L2.Th1.F
theorem _root_.solution : ThetaZeroBasic := th0Basic_of sgStarBasic sgStarQuasi altEInt
end Formalism.L2.Th1.F
