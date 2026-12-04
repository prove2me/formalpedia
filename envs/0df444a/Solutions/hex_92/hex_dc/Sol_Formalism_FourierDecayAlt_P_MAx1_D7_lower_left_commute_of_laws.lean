-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.lower_left_commute_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:48:01.988252+00:00
-- url     : https://prove2.me/submissions/afa62de6-c522-40a3-98f4-6de3d7e79f57

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_1b.hex_21.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_compA
import Theorems.hex_14.hex_18.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_compB
import Theorems.hex_35.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_compC
import Theorems.hex_d8.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx7_compA
import Theorems.hex_c0.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx7_compB
import Theorems.hex_b8.hex_66.Thm_Formalism_FourierDecayAlt_P_Mx7_compC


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
theorem _root_.solution (hSc : SSScalar) (hSh : SSShift) (hC : SSComm) (hN : NabSS) (hLN : LevNab) (hLF : LevFns)
    (hR : RhoUp) : T21Commute := by
  intro P D _ hP u v
  show t21 P D u * t21 P D v = t21 P D v * t21 P D u
  have hA := compA hLN hLF P D u v
  have hB : (ggA P D * xA P D u * l0A P D u) * weightedSumBis P D v + weightedSumBis P D u * (ggA P D * xA P D v * l0A P D v) =
      (ggA P D * xA P D v * l0A P D v) * weightedSumBis P D u + weightedSumBis P D v * (ggA P D * xA P D u * l0A P D u) := by
    unfold weightedSumBis
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l hl => compB hSc hSh hN hR P D u v l hl)
  have hCC := compC hSh hC hR P D hP u v
  unfold t21
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, hA, hCC]
  calc _ = (ggA P D * xA P D v * l0A P D v) * (ggA P D * xA P D u * l0A P D u) +
        ((ggA P D * xA P D u * l0A P D u) * weightedSumBis P D v + weightedSumBis P D u * (ggA P D * xA P D v * l0A P D v)) +
        weightedSumBis P D v * weightedSumBis P D u := by abel
    _ = _ := by rw [hB]; abel
end Formalism.FourierDecayAlt.P.MAx1.D7
