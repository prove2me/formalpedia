-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.zf_ggi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:40:25.81204+00:00
-- url     : https://prove2.me/submissions/b7d5f409-a11a-438b-bbbf-6855b71d8146

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_1f.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx1_vc_vz
import Theorems.hex_07.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_vc_vzb
import Theorems.hex_fb.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx1_vcb_vz
import Theorems.hex_11.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_vcb_vzb
import Theorems.hex_d2.hex_61.Thm_Formalism_FourierDecayAlt_P_MAx1_euler_gamma_inv_vanish
import Theorems.hex_95.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_gamma_inv_vanish
import Theorems.hex_a0.hex_42.Thm_Formalism_FourierDecayAlt_P_Mx2_vc_vz
import Theorems.hex_c4.hex_a5.Thm_Formalism_FourierDecayAlt_P_Mx2_vc_vzb
import Theorems.hex_52.hex_41.Thm_Formalism_FourierDecayAlt_P_Mx2_vcb_vz
import Theorems.hex_35.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx2_vcb_vzb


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
theorem _root_.solution : ZF D (D.inv (D.gg TT)) := fun l =>
  ⟨euler_gamma_inv_vanish hL _ (vc_vz l) (vc_vzb l), euler_gamma_inv_vanish hL _ (vcb_vz l) (vcb_vzb l)⟩
end Formalism.FourierDecayAlt.P.MAx1
