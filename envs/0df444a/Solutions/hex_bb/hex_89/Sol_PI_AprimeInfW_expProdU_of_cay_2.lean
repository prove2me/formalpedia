-- Prove2me | solution 2 for PI.AprimeInfW.expProdU_of_cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:46.07396+00:00
-- url     : https://prove2.me/submissions/8006207f-296a-492e-b344-e233bf222af3

import Mathlib
import Definitions.hex_6d.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiSmoothHolds
import Definitions.hex_77.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfStd
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Theorems.hex_d0.hex_ac.Thm_PI_AprimeInfW_psiInv_of
import Theorems.hex_76.hex_94.Thm_PI_AprimeInfW_skewLie_holds
import Theorems.hex_dc.hex_23.Thm_PI_AprimeInfW_cayId_holds
import Theorems.hex_8b.hex_78.Thm_PI_AprimeInfW_caySkew_holds
import Theorems.hex_8d.hex_85.Thm_PI_AprimeInfW_psiMeas_holds
import Theorems.hex_6b.hex_65.Thm_PI_AprimeInfW_expProdU_of_two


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
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge Matrix
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra
namespace PI.AprimeInfW
theorem _root_.solution (hC : CayProdU) (hL : LieSkewU) : ExpProdU :=
  expProdU_of_two hC psiMeas_holds (psiInv_of hL skewLie_holds caySkew_holds cayId_holds)
end PI.AprimeInfW
