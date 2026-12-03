-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.quartic_sum_commute_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:27.907876+00:00
-- url     : https://prove2.me/submissions/9c95eba2-d68a-4151-8525-d0d137bd0f0b

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_69.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sc
import Theorems.hex_9c.hex_55.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_ss_sc
import Theorems.hex_41.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_sss_sc
import Theorems.hex_15.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sc
import Theorems.hex_e8.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx5_ss_sc
import Theorems.hex_00.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx5_sss_sc
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc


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
theorem _root_.solution (Y : ℂ) (w : D.Pr) : Commute (S4 P D Y) (sc P D w) := by
  unfold S4
  exact Commute.sum_left _ _ _ fun l _ => Commute.sum_left _ _ _ fun j _ =>
    ((sss_sc P D l w).mul_left (ss_sc P D j w)).mul_left (kap_sc P D _ w)
end Formalism.FourierDecayAlt.P.MAx1.D5
