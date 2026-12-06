-- Prove2me | solution 2 for PI.AprimeInfW.grpDens_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:54:50.269071+00:00
-- url     : https://prove2.me/submissions/16f94c69-f5b3-4015-8226-49a3e4c48721

import Mathlib
import Definitions.hex_cb.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_BlockEx
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Definitions.hex_d9.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_UniInf
import Definitions.hex_78.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpHaarW
import Definitions.hex_1e.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpTop
import Theorems.hex_ab.hex_83.Thm_PI_AprimeInfW_ginfDens_of
import Theorems.hex_9b.hex_19.Thm_PI_AprimeInfW_grpDens_of
import Theorems.hex_7c.hex_a5.Thm_PI_AprimeInfW_placeChartV_of
import Theorems.hex_9e.hex_d5.Thm_PI_AprimeInfW_placeCharts_of
import Theorems.hex_7a.hex_a2.Thm_PI_AprimeInfW_unimodInf_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
namespace PI.AprimeInfW
theorem _root_.solution (hE : ExpProdU) : GrpDens :=
  grpDens_of (ginfDens_of (placeCharts_of (placeChartV_of hE))) unimodInf_holds
end PI.AprimeInfW
