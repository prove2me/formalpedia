-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.nabs_gg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:21:59.038822+00:00
-- url     : https://prove2.me/submissions/6276efda-d21e-4172-9fd3-69b5e836d9d5

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_20.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx1_euler_GG_z
import Theorems.hex_80.hex_e8.Thm_Formalism_FourierDecayAlt_P_MAx1_euler_gg_zb
import Theorems.hex_f9.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx1_nabsE_fn
import Theorems.hex_4f.hex_82.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_GG_z
import Theorems.hex_24.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_gg_zb
import Theorems.hex_2d.hex_75.Thm_Formalism_FourierDecayAlt_P_Mx2_nabsE_fn
import Theorems.hex_d8.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx4_euler_GG_z
import Theorems.hex_2c.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx4_euler_gg_zb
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
variable {r : ℕ} (D : DAlg r)
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution (a : ℝ) : nabsE D a TT * D.ggP TT = D.ggP TT * nabsE D a TT - D.zP := by
  rw [DAlg.ggP, nabsE_fn hL, euler_GG_z hL, euler_gg_zb hL, DAlg.zP]
  congr 2
  · linear_combination (D.x M.vz) * hzb hL
  · linear_combination (D.x M.vzb) * hz hL
end Formalism.FourierDecayAlt.P.MAx1
