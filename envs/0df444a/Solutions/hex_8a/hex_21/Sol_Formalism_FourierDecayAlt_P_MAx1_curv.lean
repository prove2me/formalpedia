-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.curv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:47:56.296157+00:00
-- url     : https://prove2.me/submissions/fd372df3-955f-4557-938f-fb3adb9a4bb7

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_53.hex_38.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_add
import Theorems.hex_f4.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_neg
import Theorems.hex_5c.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_comm
import Theorems.hex_c0.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx1_smul_fnP
import Theorems.hex_3b.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx1_der_fn
import Theorems.hex_1d.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx1_dz_comm
import Theorems.hex_61.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx1_key_zb
import Theorems.hex_90.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx1_euler_zeta_gamma_inv_identity
import Theorems.hex_e0.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx2_der_fn
import Theorems.hex_05.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_add
import Theorems.hex_de.hex_1e.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_comm
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_95.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_neg
import Theorems.hex_75.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx2_smul_fnP
import Theorems.hex_be.hex_1e.Thm_Formalism_FourierDecayAlt_P_Mx4_der_fn
import Theorems.hex_98.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx4_dz_comm
import Theorems.hex_0f.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx4_euler_zeta_gamma_inv_identity
import Theorems.hex_59.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx4_key_zb
import Theorems.hex_13.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_add
import Theorems.hex_96.hex_43.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_comm
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul
import Theorems.hex_99.hex_84.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_neg
import Theorems.hex_fd.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx4_smul_fnP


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable {r : ℕ} (D : DAlg r)
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution (a : ℝ) :
    (-D.dzbP + (a : ℂ) • (D.zP * D.ggiP TT)) * (D.dzP + (a : ℂ) • (D.zbP * D.ggiP TT)) -
      (D.dzP + (a : ℂ) • (D.zbP * D.ggiP TT)) * (-D.dzbP + (a : ℂ) • (D.zP * D.ggiP TT)) =
      (algebraMap ℂ D.Pr ((2 * a * TT : ℝ) : ℂ)) * D.ggiP TT * D.ggiP TT := by
  have e1 : D.dzbP * D.fnP ((a : ℂ) • (D.x M.vzb * D.inv (D.gg TT))) ((a : ℂ) • (D.x M.vz * D.inv (D.gg TT))) =
      D.fnP ((a : ℂ) • (D.x M.vzb * D.inv (D.gg TT))) ((a : ℂ) • (D.x M.vz * D.inv (D.gg TT))) * D.dzbP +
      D.fnP (D.inv (D.x M.vzb) * D.ev M.vzb ((a : ℂ) • (D.x M.vzb * D.inv (D.gg TT))))
        (D.inv (D.x M.vz) * D.ev M.vz ((a : ℂ) • (D.x M.vz * D.inv (D.gg TT)))) := by
    rw [DAlg.dzbP, der_fn hL]
  have e2 : D.dzP * D.fnP ((a : ℂ) • (D.x M.vz * D.inv (D.gg TT))) ((a : ℂ) • (D.x M.vzb * D.inv (D.gg TT))) =
      D.fnP ((a : ℂ) • (D.x M.vz * D.inv (D.gg TT))) ((a : ℂ) • (D.x M.vzb * D.inv (D.gg TT))) * D.dzP +
      D.fnP (D.inv (D.x M.vz) * D.ev M.vz ((a : ℂ) • (D.x M.vz * D.inv (D.gg TT))))
        (D.inv (D.x M.vzb) * D.ev M.vzb ((a : ℂ) • (D.x M.vzb * D.inv (D.gg TT)))) := by
    rw [DAlg.dzP, der_fn hL]
  rw [mul_assoc, ← Algebra.smul_def, DAlg.zP, DAlg.zbP, DAlg.ggiP, multiplierPair_mul, multiplierPair_mul, multiplierPair_mul, smul_fnP, smul_fnP,
    smul_fnP]
  simp only [map_smul, mul_smul_comm, euler_zeta_gamma_inv_identity hL, key_zb hL] at e1 e2
  have e3 := multiplierPair_comm D ((a : ℂ) • (D.x M.vz * D.inv (D.gg TT))) ((a : ℂ) • (D.x M.vzb * D.inv (D.gg TT)))
    ((a : ℂ) • (D.x M.vzb * D.inv (D.gg TT))) ((a : ℂ) • (D.x M.vz * D.inv (D.gg TT)))
  have e4 : D.fnP (((2 * a * TT : ℝ) : ℂ) • (D.inv (D.gg TT) * D.inv (D.gg TT)))
      (((2 * a * TT : ℝ) : ℂ) • (D.inv (D.gg TT) * D.inv (D.gg TT))) =
      -D.fnP ((a : ℂ) • -(algebraMap ℂ D.R (TT : ℂ) * (D.inv (D.gg TT) * D.inv (D.gg TT))))
        ((a : ℂ) • -(algebraMap ℂ D.R (TT : ℂ) * (D.inv (D.gg TT) * D.inv (D.gg TT)))) -
      D.fnP ((a : ℂ) • -(algebraMap ℂ D.R (TT : ℂ) * (D.inv (D.gg TT) * D.inv (D.gg TT))))
        ((a : ℂ) • -(algebraMap ℂ D.R (TT : ℂ) * (D.inv (D.gg TT) * D.inv (D.gg TT)))) := by
    rw [multiplierPair_neg, sub_eq_add_neg, multiplierPair_neg, multiplierPair_add]
    have : (((2 * a * TT : ℝ) : ℂ) • (D.inv (D.gg TT) * D.inv (D.gg TT))) =
        -((a : ℂ) • -(algebraMap ℂ D.R (TT : ℂ) * (D.inv (D.gg TT) * D.inv (D.gg TT)))) +
        -((a : ℂ) • -(algebraMap ℂ D.R (TT : ℂ) * (D.inv (D.gg TT) * D.inv (D.gg TT)))) := by
      simp only [Algebra.smul_def]
      push_cast
      simp only [map_ofNat, map_mul]
      ring
    rw [← this]
  rw [e4]
  simp only [add_mul, mul_add, neg_mul, mul_neg]
  rw [e1, e2, e3, dz_comm hL]
  abel
end Formalism.FourierDecayAlt.P.MAx1
