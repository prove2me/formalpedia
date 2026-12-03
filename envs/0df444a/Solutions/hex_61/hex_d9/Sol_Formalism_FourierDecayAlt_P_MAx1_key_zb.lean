-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.key_zb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:49.641649+00:00
-- url     : https://prove2.me/submissions/44b37ee5-b7b8-4ac9-9758-d4ad8b8102d1

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_fa.hex_99.Thm_Formalism_FourierDecayAlt_P_MAx1_ev_inv
import Theorems.hex_06.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx1_ec
import Theorems.hex_80.hex_e8.Thm_Formalism_FourierDecayAlt_P_MAx1_euler_gg_zb
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_42.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx2_ec
import Theorems.hex_24.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_gg_zb
import Theorems.hex_38.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx4_ec
import Theorems.hex_2c.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx4_euler_gg_zb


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
theorem _root_.solution : D.inv (D.x M.vzb) * D.ev M.vzb (D.x M.vzb * D.inv (D.gg TT)) =
    -(algebraMap ℂ D.R (TT : ℂ) * (D.inv (D.gg TT) * D.inv (D.gg TT))) := by
  have hg : D.x M.vz * D.x M.vzb = D.gg TT + algebraMap ℂ D.R (TT : ℂ) := by unfold DAlg.gg; ring
  rw [hL.leibniz, ec hL, if_pos rfl, ev_inv hL _ _ hL.unit_gg, euler_gg_zb hL, hg]
  linear_combination (D.inv (D.gg TT) - D.inv (D.gg TT) * D.inv (D.gg TT) * (D.gg TT + algebraMap ℂ D.R (TT : ℂ)))
    * hzb hL + (-(D.inv (D.gg TT))) * hgi hL
end Formalism.FourierDecayAlt.P.MAx1
