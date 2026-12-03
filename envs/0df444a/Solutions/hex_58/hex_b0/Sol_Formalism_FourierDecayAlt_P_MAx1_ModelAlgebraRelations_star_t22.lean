-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.star_t22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:07:03.666153+00:00
-- url     : https://prove2.me/submissions/abe4019b-5d9e-47a5-8496-11ffc2ad5199

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_4f.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_kap
import Theorems.hex_b6.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_xC
import Theorems.hex_01.hex_cb.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_kap
import Theorems.hex_1b.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_g__1bd6f5
import Theorems.hex_bd.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_g__bd0712
import Theorems.hex_36.hex_92.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_xC
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_ad.hex_af.Thm_Formalism_FourierDecayAlt_P_Mx5_star_xC
import Theorems.hex_63.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_g__636104
import Theorems.hex_b5.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx6_star_g__b50cdc
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_82.hex_5f.Thm_Formalism_FourierDecayAlt_P_Mx6_star_xC
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
theorem _root_.solution (u : ℂ) : star (t22 P D (star u)) = t22 P D u := by
  rw [t22, t22, star_mul, star_g, xA, xA, star_kap, kap_g]
  congr 2
  funext π
  exact star_xC P π u
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
