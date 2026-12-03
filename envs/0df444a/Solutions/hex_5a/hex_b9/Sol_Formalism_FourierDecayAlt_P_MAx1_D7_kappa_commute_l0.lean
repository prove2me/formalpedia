-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.kappa_commute_l0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:39.13299+00:00
-- url     : https://prove2.me/submissions/5928ae5a-333d-4981-9fb2-5464ac53dcb4

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_constant_eq_shift
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_d7.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_nab
import Theorems.hex_6b.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lowering_constant_eq_shift
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_6b.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_nab
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_b0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_constant_eq_shift
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (f : Ty P → ℂ) (Y : ℂ) : Commute (kap P D f) (l0A P D Y) := by
  rw [lowering_constant_eq_shift]
  exact ((kap_comm_nab P D f).neg_right).sub_right
    (((kap_comm_sc P D f _).mul_right (kap_comm_sc P D f _)).smul_right _)
end Formalism.FourierDecayAlt.P.MAx1.D7
