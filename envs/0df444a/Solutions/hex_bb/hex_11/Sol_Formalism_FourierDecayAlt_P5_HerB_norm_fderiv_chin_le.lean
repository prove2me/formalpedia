-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.norm_fderiv_chin_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:44:42.351465+00:00
-- url     : https://prove2.me/submissions/0e21b378-5340-4cfb-8503-1281975ab497

import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Theorems.hex_12.hex_77.Thm_Formalism_FourierDecayAlt_P5_HerB_chi_contDiff
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution {C : ℝ} (hC : ∀ w, ‖fderiv ℝ chi w‖ ≤ C) (n : ℕ) (w : ℂ) :
    ‖fderiv ℝ (chin n) w‖ ≤ C := by
  have hs0 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hs1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hd : HasFDerivAt (chin n)
      ((fderiv ℝ chi (((n : ℝ) + 1)⁻¹ • w)).comp (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℂ)) w := by
    have h1 := (chi_contDiff.differentiable (by simp) (((n : ℝ) + 1)⁻¹ • w)).hasFDerivAt
    have h2 : HasFDerivAt (fun v : ℂ => ((n : ℝ) + 1)⁻¹ • v) (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℂ) w :=
      (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
    exact h1.comp w h2
  have hn : ‖((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    have := (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ 1)
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ ℂ)]
  rw [hd.fderiv]
  calc _ ≤ ‖fderiv ℝ chi (((n : ℝ) + 1)⁻¹ • w)‖ * ‖((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * 1 := mul_le_mul (hC _) hn (norm_nonneg _) (le_trans (norm_nonneg _) (hC 0))
    _ = C := mul_one C
end Formalism.FourierDecayAlt.P5.HerB
