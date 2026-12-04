-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.qQHerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:39:54.003455+00:00
-- url     : https://prove2.me/submissions/53689761-2b2f-4704-b375-c4e936b47cf6

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f8.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_t22
import Theorems.hex_5f.hex_5a.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_t21
import Theorems.hex_40.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_t12
import Theorems.hex_95.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_t11
import Theorems.hex_a1.hex_0b.Thm_Formalism_FourierDecayAlt_P_Mx5_star_t11
import Theorems.hex_06.hex_4d.Thm_Formalism_FourierDecayAlt_P_Mx5_star_t12
import Theorems.hex_b3.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_star_t21
import Theorems.hex_09.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx5_star_t22
import Theorems.hex_97.hex_21.Thm_Formalism_FourierDecayAlt_P_Mx6_star_t22
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution : QQHerm := by
  intro P D _ _ Y
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrFun (congrFun (star_t11 P D Y) _) _
  · exact congrFun (congrFun (star_t21 P D Y) _) _
  · exact congrFun (congrFun (star_t12 P D Y) _) _
  · exact congrFun (congrFun (star_t22 P D Y) _) _
end Formalism.FourierDecayAlt.P.MAx1.D5
