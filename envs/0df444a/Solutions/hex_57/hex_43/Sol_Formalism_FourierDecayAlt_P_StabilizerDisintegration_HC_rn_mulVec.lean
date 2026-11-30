-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.rn_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:04:31.032055+00:00
-- url     : https://prove2.me/submissions/269704c7-40d8-4c60-81ff-5e7e37c8d17f

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_4f.hex_58.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_mulVec_eB
import Theorems.hex_c2.hex_8f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_wb_ll
import Theorems.hex_b0.hex_c1.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_wb_r
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_70.hex_71.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_eq
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux2
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
theorem _root_.solution (x : RC k r 0) {y : Fin (2 * r + k + 1) → ℂ} (hy : inWb k r y) :
    (∀ a, (Rn k r 0 x *ᵥ y) (eB k r 0 (Sum.inl (Sum.inl a))) = (a12 x *ᵥ yb y) a) ∧
    (∀ v, (Rn k r 0 x *ᵥ y) (eB k r 0 (Sum.inl (Sum.inr v))) = yb y v) ∧
    (∀ a, (Rn k r 0 x *ᵥ y) (eB k r 0 (Sum.inr a)) = 0) := by
  have key : ∀ p, (Rn k r 0 x *ᵥ y) (eB k r 0 p) =
      ∑ v, Rn k r 0 x (eB k r 0 p) (eB k r 0 (Sum.inl (Sum.inr v))) * yb y v := by
    intro p
    rw [mulVec_eB, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [wb_ll hy, wb_r hy, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    rfl
  refine ⟨fun a => ?_, fun v => ?_, fun a => ?_⟩ <;> rw [key] <;>
    simp [Ux3.rn_eq, block3_apply, a12, Matrix.mulVec, dotProduct, yb, Matrix.one_apply]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
