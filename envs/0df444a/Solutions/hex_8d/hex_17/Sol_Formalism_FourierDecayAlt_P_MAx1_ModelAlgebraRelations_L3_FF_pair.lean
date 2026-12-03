-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3.FF_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:36.423905+00:00
-- url     : https://prove2.me/submissions/7514aa5c-52fd-41dd-840c-845ae57cb824

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_26.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_mul
import Theorems.hex_26.hex_cd.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_mul
import Theorems.hex_47.hex_49.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_FF_eq
import Theorems.hex_35.hex_0f.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_ee_diag
import Theorems.hex_62.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_ee_off_diagonal_first
import Theorems.hex_8a.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_ee_off_diagonal_second
import Theorems.hex_59.hex_f3.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_comm_tgt
import Theorems.hex_43.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_mul
import Theorems.hex_17.hex_60.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_FF_eq
import Theorems.hex_9b.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_comm_tgt
import Theorems.hex_57.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_ee_diag
import Theorems.hex_d5.hex_9d.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_ee_off_diagonal_first
import Theorems.hex_fc.hex_97.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_ee_off_diagonal_second
import Theorems.hex_fb.hex_7f.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_mul
import Theorems.hex_a1.hex_14.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
theorem _root_.solution (hC : SSComm) (hP : P.OK) {i j : ℕ} (hi : i ∈ Icc 1 (P.k - 1))
    (hj : j ∈ Icc 1 (P.k - 1)) (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    FF P D i j u v + FF P D j i u v = 0 := by
  by_cases hne : j = i
  · subst hne
    rw [FF_eq P D _ hj, ee_diag P hj u v hu hv, map_zero, zero_mul, add_zero]
  · rw [FF_eq P D _ hj, FF_eq P D _ hi, ee_off_diagonal_first P hi hj hne u v hu hv, ee_off_diagonal_second P hi hj hne u v hu hv,
      map_neg, ← kap_mul, ← kap_mul, neg_mul, mul_assoc, mul_assoc, comm_tgt P D hC hP hi hj hne,
      add_neg_cancel]
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
