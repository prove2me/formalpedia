-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB.scalar_partial_fraction_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:02:23.659746+00:00
-- url     : https://prove2.me/submissions/144045db-2895-41d7-a2b9-f1288b904800

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_88.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_good0
import Theorems.hex_c5.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_good1
import Theorems.hex_c5.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_quad
import Theorems.hex_78.hex_fd.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_weighted_sum_difference_identity
import Theorems.hex_bd.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_rc_inj
import Theorems.hex_5b.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_weight_model_identity
import Theorems.hex_1d.hex_10.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_q_polynomial_monic
import Theorems.hex_61.hex_20.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_natDegree_q1_polynomial
import Theorems.hex_ea.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_q_eval
import Theorems.hex_5b.hex_5a.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_model_root
import Theorems.hex_18.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_s_eq
import Theorems.hex_36.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_good0
import Theorems.hex_28.hex_c4.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_good1
import Theorems.hex_41.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_coordinate_product_eq
import Theorems.hex_ac.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_x_eval_shift_prod
import Theorems.hex_e8.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_coordinate_product_eq
import Theorems.hex_38.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_good0
import Theorems.hex_85.hex_5d.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_good1
import Theorems.hex_46.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_model_root
import Theorems.hex_15.hex_ba.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_natDegree_q1_polynomial
import Theorems.hex_0e.hex_cd.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_q_eval
import Theorems.hex_af.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_q_polynomial_monic
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad
import Theorems.hex_c3.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_rc_inj
import Theorems.hex_8d.hex_35.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_s_eq
import Theorems.hex_ab.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_weight_model_identity
import Theorems.hex_2f.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_weighted_sum_difference_identity
import Theorems.hex_f9.hex_ed.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_x_eval_shift_prod
import Theorems.hex_45.hex_e3.Thm_Formalism_FourierDecayAlt_P_Mx6_good0
import Theorems.hex_05.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_good1
import Theorems.hex_62.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx7_natDegree_q1_polynomial
import Theorems.hex_90.hex_3f.Thm_Formalism_FourierDecayAlt_P_Mx7_q_polynomial_monic
import Theorems.hex_c6.hex_82.Thm_Formalism_FourierDecayAlt_P_Mx7_weighted_sum_difference_identity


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB
open Matrix Finset Polynomial  Formalism.FourierDecayAlt
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB
theorem _root_.solution (P : Par) (hP : P.OK) (π : Ty P) (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) * ((u + v + 1 + 2 * (aC P π : ℂ)) * (P.TT : ℂ) + ∑ j ∈ Icc 1 (P.k - 1),
      (((Nrm P j π : ℝ) : ℂ) / ((u + (rho P π j : ℂ) + 1) * (v + (rho P π j : ℂ) + 1)) -
        ((NrmDown P j π : ℝ) : ℂ) / ((u + (rho P π j : ℂ)) * (v + (rho P π j : ℂ))))) =
      qC P v / (xC P π v * xC P π (v + 1)) - qC P u / (xC P π u * xC P π (u + 1)) := by
  have hc : -((P.T : ℂ) * P.T') ≠ 0 := by
    have h1 : (P.T : ℂ) ≠ 0 := by exact_mod_cast hP.T_pos.ne'
    have h2 : (P.T' : ℂ) ≠ 0 := by exact_mod_cast hP.T'_pos.ne'
    exact neg_ne_zero.2 (mul_ne_zero h1 h2)
  obtain ⟨c0, hw⟩ := quad (rc_inj P hP π) (q_polynomial_monic P) (natDegree_q1_polynomial P hP) hc
    (fun l => ((NrmDown P l π : ℝ) : ℂ)) (weight_model_identity P hP π) (model_root P hP π)
  rw [s_eq P hP π] at hw
  have h := weighted_sum_difference_identity (fun l => ((NrmDown P l π : ℝ) : ℂ)) (weight_model_identity P hP π) _ _ c0 hw u v
    (good0 hu π) (good1 hu π) (good0 hv π) (good1 hv π)
  rw [q_eval, q_eval, ← coordinate_product_eq, ← coordinate_product_eq, ← x_eval_shift_prod, ← x_eval_shift_prod] at h
  rw [← h]
  have hT : (P.TT : ℂ) = (P.T : ℂ) * P.T' := by unfold Par.TT; push_cast; ring
  rw [hT]
  have : ∀ j, (rho P π j : ℂ) = rc P π j := fun _ => rfl
  simp only [this]
  ring
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB
