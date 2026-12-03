-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.star_l0_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:21:58.851771+00:00
-- url     : https://prove2.me/submissions/0d136b6d-c103-41c3-96a0-7ef2ce3674b3

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_92.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_zb
import Theorems.hex_1b.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_ggi
import Theorems.hex_b7.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_nab
import Theorems.hex_d5.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_l0_eq_neg_nabla_sub
import Theorems.hex_2c.hex_5d.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_raising_constant_eq_nabla_star
import Theorems.hex_29.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_half
import Theorems.hex_05.hex_c5.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_gamma_inv_commute_zeta
import Theorems.hex_96.hex_94.Thm_Formalism_FourierDecayAlt_P_Fr9_l0_eq_neg_nabla_sub
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_a3.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx5_gamma_inv_commute_zeta
import Theorems.hex_aa.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx5_l0_eq_neg_nabla_sub
import Theorems.hex_49.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx5_raising_constant_eq_nabla_star
import Theorems.hex_52.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx5_star_ggi
import Theorems.hex_77.hex_4a.Thm_Formalism_FourierDecayAlt_P_Mx5_star_half
import Theorems.hex_69.hex_a5.Thm_Formalism_FourierDecayAlt_P_Mx5_star_nab
import Theorems.hex_1c.hex_fb.Thm_Formalism_FourierDecayAlt_P_Mx5_star_zb
import Theorems.hex_14.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx6_star_zb
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
theorem _root_.solution (Y : ℂ) (hY : star Y = Y) : star (l0A P D (Y - 1)) = m0A P D Y := by
  rw [l0_eq_neg_nabla_sub, raising_constant_eq_nabla_star, star_sub, star_neg, star_smul, star_mul, star_nab, star_zb, star_ggi, star_add,
    star_sub, star_one, star_half, hY, gamma_inv_commute_zeta]
  congr 2; ring
end Formalism.FourierDecayAlt.P.MAx1.D5
