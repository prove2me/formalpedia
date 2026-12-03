-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3.lam_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:57:28.479171+00:00
-- url     : https://prove2.me/submissions/15892aca-60f6-49ec-938d-1b92bd58a980

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_26.hex_16.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_mul
import Theorems.hex_26.hex_cd.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_mul
import Theorems.hex_ba.hex_e5.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_S_shift
import Theorems.hex_14.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_rho_up
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_43.hex_1c.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_mul
import Theorems.hex_b4.hex_88.Thm_Formalism_FourierDecayAlt_P_Mx6_S_shift
import Theorems.hex_fb.hex_7f.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_mul
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_rho_up
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_a1.hex_14.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_mul
import Theorems.hex_04.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx7_rho_up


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
theorem _root_.solution (i : ℕ) {j : ℕ} (hj : j ∈ Icc 1 (P.k - 1)) (a b : ℂ) :
    lam P D i a * lam P D j b = kap P D (rr P i a * sh P i j b) * (SS P D i * SS P D j) := by
  have h := S_shift P D i (rr P j b) (sh P i j b) (fun π π' hU => by
    simp only [sh, rr]
    rw [rho_up P hU hj]
    congr 1
    ring)
  unfold lam
  calc kap P D (rr P i a) * SS P D i * (kap P D (rr P j b) * SS P D j)
      = kap P D (rr P i a) * (SS P D i * kap P D (rr P j b)) * SS P D j := by simp only [mul_assoc]
    _ = kap P D (rr P i a) * (kap P D (sh P i j b) * SS P D i) * SS P D j := by rw [h]
    _ = _ := by rw [← kap_mul]; simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.L3
