-- Prove2me | solution 2 for PI.AprimeInfW.expProdU_of_hua
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:56:37.314292+00:00
-- url     : https://prove2.me/submissions/71702b51-f10a-47ba-80e1-286541dac5bc

import Mathlib
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_3d.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpTop
import Theorems.hex_ec.hex_dc.Thm_PI_AprimeInfW_expProdU_of_G
import Theorems.hex_8d.hex_7e.Thm_PI_AprimeInfW_cayDensG_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW
namespace PI.AprimeInfW
theorem _root_.solution (h1 : CayDensEx) (h2 : CayValId) : ExpProdU := expProdU_of_G (cayDensG_of h1 h2)
end PI.AprimeInfW
