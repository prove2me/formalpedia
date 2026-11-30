-- Prove2me | solution 1 for Formalism.L2.Th1.F.th0LogDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T01:22:36.713889+00:00
-- url     : https://prove2.me/submissions/2cdd9254-9e05-4164-8518-36590414f3f7

import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_SigmaLogDeriv2
import Definitions.hex_85.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_QuasiPeriodConstUniqueOf
import Definitions.hex_ab.hex_18.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_OperatorUComm
import Definitions.hex_d9.hex_49.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_SgStar
import Definitions.hex_9e.hex_c7.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HermHalfRight
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Theorems.hex_22.hex_06.Thm_Formalism_L2_Th1_F_etaSplit
import Theorems.hex_4f.hex_f9.Thm_Formalism_L2_Th1_F_sigmaLogDeriv
import Theorems.hex_e9.hex_4b.Thm_Formalism_L2_Th1_F_th0LogDeriv_of
import Theorems.hex_7c.hex_19.Thm_Formalism_L2_Th1_F_zetaOdd
import Theorems.hex_3d.hex_bd.Thm_Formalism_L2_Th1_F_zetaQuasi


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
theorem _root_.solution : ThetaZeroLogDerivative := th0LogDeriv_of sigmaLogDeriv etaSplit zetaQuasi zetaOdd
end Formalism.L2.Th1.F
