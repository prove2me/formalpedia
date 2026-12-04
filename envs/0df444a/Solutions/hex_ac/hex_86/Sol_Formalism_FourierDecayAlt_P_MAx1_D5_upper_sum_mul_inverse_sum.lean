-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.upper_sum_mul_inverse_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:47:34.839686+00:00
-- url     : https://prove2.me/submissions/8817f65e-18e3-4cb3-a027-7d89ecad91c7

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_6b.hex_79.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sum
import Theorems.hex_39.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_diag_term
import Theorems.hex_ca.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_off_term
import Theorems.hex_92.hex_1b.Thm_Formalism_FourierDecayAlt_P_Mx5_diag_term
import Theorems.hex_0c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sum
import Theorems.hex_37.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_off_term
import Theorems.hex_1a.hex_72.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_kap_sum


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
theorem _root_.solution (hN : ∀ l ∈ Icc 1 (P.k - 1), star (SS P D l) * SS P D l = kap P D fun π => ((Nrm P l π : ℝ) : ℂ))
    (Y : ℂ) (hx : ∀ π, xC P π Y ≠ 0) :
    S12 P D Y * ∑ j ∈ Icc 1 (P.k - 1), (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * SS P D j =
      (kap P D fun π => ∑ l ∈ Icc 1 (P.k - 1),
        xEx P {l} π Y * ((Nrm P l π : ℝ) : ℂ) * (Y + (rho P π l : ℂ) + 1)⁻¹) + S4 P D Y := by
  have h : ∀ l ∈ Icc 1 (P.k - 1), (kap P D fun π => xEx P {l} π Y) * star (SS P D l) *
      ∑ j ∈ Icc 1 (P.k - 1), (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * SS P D j =
      (kap P D fun π => xEx P {l} π Y * ((Nrm P l π : ℝ) : ℂ) * (Y + (rho P π l : ℂ) + 1)⁻¹) +
        ∑ j ∈ (Icc 1 (P.k - 1)).erase l, star (SS P D l) * SS P D j * kap P D fun π => xEx P {l, j} π Y := by
    intro l hl
    rw [mul_sum, ← add_sum_erase _ _ hl, diag_term P D (hN l hl) Y hl,
      sum_congr rfl fun j hj => off_term P D Y hx (mem_of_mem_erase hj) (ne_of_mem_erase hj)]
  rw [S12, S4, sum_mul, sum_congr rfl h, sum_add_distrib, kap_sum]
end Formalism.FourierDecayAlt.P.MAx1.D5
