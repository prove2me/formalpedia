-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.star_t21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:12:10.24025+00:00
-- url     : https://prove2.me/submissions/318daf9b-2724-4ff8-a4e9-3849b01dd86d

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_ae.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_gg
import Theorems.hex_fe.hex_bd.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_lowering_constant
import Theorems.hex_41.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kappa_commute_raising_constant
import Theorems.hex_69.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_xA
import Theorems.hex_db.hex_ed.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_lower_sum
import Theorems.hex_20.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_ggi_kap_gg
import Theorems.hex_19.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx5_ggi_kap_gg
import Theorems.hex_52.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_raising_constant
import Theorems.hex_80.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx5_star_gg
import Theorems.hex_5c.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx5_star_lower_sum
import Theorems.hex_d1.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx5_star_lowering_constant
import Theorems.hex_80.hex_57.Thm_Formalism_FourierDecayAlt_P_Mx5_star_xA
import Theorems.hex_a4.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_raising_constant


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
theorem _root_.solution (Y : ℂ) : star (t21 P D Y) = t12 P D (star Y) := by
  unfold t21 t12
  rw [star_add, star_mul, star_mul, star_lower_sum, star_lowering_constant, star_xA, star_gg]
  have h : ggA P D * m0A P D (star Y) * ggiA P D * (xA P D (star Y) * ggA P D) =
      ggA P D * xA P D (star Y) * m0A P D (star Y) := by
    rw [mul_assoc _ (ggiA P D), xA, ggi_kap_gg, mul_assoc, ← (kappa_commute_raising_constant P D _ _).eq, mul_assoc]
  rw [h]
end Formalism.FourierDecayAlt.P.MAx1.D5
