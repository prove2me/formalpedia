-- Prove2me | solution 1 for PI.AprimeInfW.placeJacAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T19:07:02.903405+00:00
-- url     : https://prove2.me/submissions/38abebb8-5047-4182-9372-1aba1f252e6b

import Mathlib
import Definitions.hex_78.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceJacHolds
import Definitions.hex_97.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormSqDetOfUnitary
import Definitions.hex_c3.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceJacAllHolds
import Theorems.hex_e7.hex_97.Thm_PI_AprimeInfW_placeJacAll_of
import Theorems.hex_7f.hex_9d.Thm_PI_AprimeInfW_placeJac_holds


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
theorem _root_.solution : PlaceJacAll := placeJacAll_of placeJac_holds
end PI.AprimeInfW
