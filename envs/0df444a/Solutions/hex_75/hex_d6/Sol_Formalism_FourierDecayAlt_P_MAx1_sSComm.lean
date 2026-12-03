-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.sSComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:21:03.849141+00:00
-- url     : https://prove2.me/submissions/1ee093ef-8e56-4221-8c56-f75e32732c69

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_d2.hex_c4.Thm_Formalism_FourierDecayAlt_P_MAx1_ioR_sR
import Theorems.hex_4d.hex_b7.Thm_Formalism_FourierDecayAlt_P_MAx1_ioR_diag
import Theorems.hex_3e.hex_48.Thm_Formalism_FourierDecayAlt_P_Mx4_ioR_diag
import Theorems.hex_20.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx4_ioR_sR
import Theorems.hex_85.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx4_r_comm
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [hF : Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : SSComm := by
  intro P D _ hP l hl j hj hjl
  have e1 : (kap P D fun π => ((rho P π j - rho P π l - 1 : ℝ) : ℂ)) =
      ioR P D (Matrix.diagonal fun π => rho P π j - rho P π l - 1) := (ioR_diag P D _).symm
  have e2 : (kap P D fun π => ((rho P π j - rho P π l + 1 : ℝ) : ℂ)) =
      ioR P D (Matrix.diagonal fun π => rho P π j - rho P π l + 1) := (ioR_diag P D _).symm
  rw [e1, e2, ← ioR_sR P D l, ← ioR_sR P D j]
  simp only [← map_mul]
  rw [Mx4.r_comm P hP l j hl hj hjl]
end Formalism.FourierDecayAlt.P.MAx1
