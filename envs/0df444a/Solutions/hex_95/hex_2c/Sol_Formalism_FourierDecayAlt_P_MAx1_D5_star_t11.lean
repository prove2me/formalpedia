-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.star_t11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:14:06.813176+00:00
-- url     : https://prove2.me/submissions/7c98da5f-7de6-4390-8b35-b4d9f84e6a23

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_4f.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_kap
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_ggi_gg
import Theorems.hex_ae.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_gg
import Theorems.hex_1b.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_ggi
import Theorems.hex_fe.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_lowering_constant
import Theorems.hex_ae.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_raising_constant
import Theorems.hex_be.hex_2e.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kappa_commute_l0
import Theorems.hex_41.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kappa_commute_raising_constant
import Theorems.hex_69.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_xA
import Theorems.hex_db.hex_ed.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_lower_sum
import Theorems.hex_d7.hex_8c.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_upper_sum
import Theorems.hex_32.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_quartic_sum
import Theorems.hex_e8.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_wC
import Theorems.hex_d9.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_ggi
import Theorems.hex_50.hex_50.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_quartic_sum_gamma_inv_comm
import Theorems.hex_20.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_ggi_kap_gg
import Theorems.hex_16.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_conj_eq_of_nonneg_real
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_d2.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx5_conj_eq_of_nonneg_real
import Theorems.hex_c4.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx5_ggi_gg
import Theorems.hex_19.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx5_ggi_kap_gg
import Theorems.hex_08.hex_a2.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_ggi
import Theorems.hex_45.hex_77.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_l0
import Theorems.hex_52.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_raising_constant
import Theorems.hex_d4.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_quartic_sum_gamma_inv_comm
import Theorems.hex_80.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx5_star_gg
import Theorems.hex_52.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx5_star_ggi
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_5c.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx5_star_lower_sum
import Theorems.hex_d1.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx5_star_lowering_constant
import Theorems.hex_05.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx5_star_quartic_sum
import Theorems.hex_df.hex_95.Thm_Formalism_FourierDecayAlt_P_Mx5_star_raising_constant
import Theorems.hex_83.hex_9b.Thm_Formalism_FourierDecayAlt_P_Mx5_star_upper_sum
import Theorems.hex_43.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx5_star_wC
import Theorems.hex_80.hex_57.Thm_Formalism_FourierDecayAlt_P_Mx5_star_xA
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4a.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_l0
import Theorems.hex_a4.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_raising_constant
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
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution (Y : ℂ) : star (t11 P D Y) = t11 P D (star Y) := by
  unfold t11
  simp only [star_add, star_mul, star_lower_sum, star_upper_sum, star_quartic_sum, star_lowering_constant, star_raising_constant, star_xA, star_gg,
    star_ggi, star_kap, star_wC]
  rw [conj_eq_of_nonneg_real (ggA P D) (ggiA P D) (xA P D (star Y)) (m0A P D (star Y)) (l0A P D (star Y)) (ggi_gg P D)
    (ggi_kap_gg P D _) (kappa_commute_raising_constant P D _ _) (kappa_commute_l0 P D _ _), kap_ggi, quartic_sum_gamma_inv_comm]
  have h : S12 P D (star Y) * (ggiA P D * (ggA P D * l0A P D (star Y) * ggiA P D * ggA P D)) =
      S12 P D (star Y) * l0A P D (star Y) := by
    congr 1
    rw [mul_assoc (ggA P D * l0A P D (star Y)), ggi_gg, mul_one, ← mul_assoc, ggi_gg, one_mul]
  rw [h]
  abel
end Formalism.FourierDecayAlt.P.MAx1.D5
