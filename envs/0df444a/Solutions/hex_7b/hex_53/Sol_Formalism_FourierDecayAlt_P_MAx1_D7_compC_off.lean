-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.compC_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:34.226421+00:00
-- url     : https://prove2.me/submissions/b91be4cd-9a96-44c5-9ccf-0066225eeeed

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_92.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_xEx_pair
import Theorems.hex_49.hex_32.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_D7_xEx_pair__d3421e6ea639
import Theorems.hex_5b.hex_1e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_sh_pair
import Theorems.hex_ea.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_TT_eq
import Theorems.hex_92.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx7_TT_eq
import Theorems.hex_60.hex_2f.Thm_Formalism_FourierDecayAlt_P_Mx7_sh_pair
import Theorems.hex_62.hex_76.Thm_Formalism_FourierDecayAlt_P_Mx7_xEx_pair
import Theorems.hex_15.hex_d8.Thm_P2M_Formalism_FourierDecayAlt_P_Mx7_xEx_pair__9b8c59969b7c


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
theorem _root_.solution (hSh : SSShift) (hC : SSComm) (hR : RhoUp) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (hP : P.OK) (u v : ℂ) (l j : ℕ)
    (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l) :
    ((SS P D l * kap P D fun π => xEx P {l} π u) * (SS P D j * kap P D fun π => xEx P {j} π v) -
      (SS P D l * kap P D fun π => xEx P {l} π v) * (SS P D j * kap P D fun π => xEx P {j} π u)) +
    ((SS P D j * kap P D fun π => xEx P {j} π u) * (SS P D l * kap P D fun π => xEx P {l} π v) -
      (SS P D j * kap P D fun π => xEx P {j} π v) * (SS P D l * kap P D fun π => xEx P {l} π u)) = 0 := by
  rw [TT_eq P D l j _ _ _ (sh_pair hSh hR P D l j hj hjl u), TT_eq P D l j _ _ _ (sh_pair hSh hR P D l j hj hjl v),
    TT_eq P D j l _ _ _ (sh_pair hSh hR P D j l hl (Ne.symm hjl) u),
    TT_eq P D j l _ _ _ (sh_pair hSh hR P D j l hl (Ne.symm hjl) v), ← mul_sub, ← mul_sub, ← map_sub, ← map_sub]
  have h12 : ((fun π => xEx P {l, j} π u * (u + 1 + (rho P π j : ℂ))) * fun π => xEx P {j} π v) -
      ((fun π => xEx P {l, j} π v * (v + 1 + (rho P π j : ℂ))) * fun π => xEx P {j} π u) =
      -((fun π => ((rho P π j - rho P π l + 1 : ℝ) : ℂ)) *
        fun π => (u - v) * (xEx P {l, j} π u * xEx P {l, j} π v)) := by
    funext π
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
    rw [xEx_pair' P π v l j hl hjl, xEx_pair' P π u l j hl hjl]
    push_cast; ring
  have h34 : ((fun π => xEx P {j, l} π u * (u + 1 + (rho P π l : ℂ))) * fun π => xEx P {l} π v) -
      ((fun π => xEx P {j, l} π v * (v + 1 + (rho P π l : ℂ))) * fun π => xEx P {l} π u) =
      (fun π => ((rho P π j - rho P π l - 1 : ℝ) : ℂ)) *
        fun π => (u - v) * (xEx P {l, j} π u * xEx P {l, j} π v) := by
    funext π
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [xEx_pair P π v l j hj hjl, xEx_pair P π u l j hj hjl, Finset.pair_comm j l]
    push_cast; ring
  rw [h12, h34, map_neg, map_mul, map_mul, ← mul_assoc (SS P D j * SS P D l), hC P D hP l hl j hj hjl, mul_neg,
    mul_assoc (SS P D l * SS P D j), neg_add_cancel]
end Formalism.FourierDecayAlt.P.MAx1.D7
