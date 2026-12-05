-- Prove2me | solution 1 for PI.AprimeInfW.expProdU_of_hua
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:22:46.699611+00:00
-- url     : https://prove2.me/submissions/10888ac8-cda7-4389-abf4-562940455157

import Mathlib
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Definitions.hex_3d.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpTop
import Theorems.hex_8d.hex_7e.Thm_PI_AprimeInfW_cayDensG_of
import Theorems.hex_ec.hex_dc.Thm_PI_AprimeInfW_expProdU_of_G
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AprimeInfW
theorem solution (h1 : CayDensEx) (h2 : CayValId) : ExpProdU := by
  exact expProdU_of_G (cayDensG_of h1 h2)
