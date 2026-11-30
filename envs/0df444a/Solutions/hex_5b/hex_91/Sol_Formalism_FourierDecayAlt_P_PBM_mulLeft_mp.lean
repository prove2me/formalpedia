-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.mulLeft_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:45:45.008712+00:00
-- url     : https://prove2.me/submissions/f94b4642-a193-4c0d-a4da-d8a8f301c9cc

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_91.hex_46.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_row_mp
import Theorems.hex_76.hex_d7.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_swap_mp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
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
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (a : B.Mat k ρ) (ha : Complex.normSq a.det = 1) :
    MeasurePreserving (fun y : Fin (2 * ρ + k + 1) → Fin j → ℂ => Matrix.of.symm (a * Matrix.of y)) volume volume := by
  have h1 := Dx2.SL.swap_mp (2 * ρ + k + 1) j
  have h2 : MeasurePreserving (fun (y : Fin j → Fin (2 * ρ + k + 1) → ℂ) (i : Fin j) => Matrix.vecMul (y i) aᵀ)
      volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume) (f := fun _ x => Matrix.vecMul x aᵀ)
      (fun _ => Dx2.SL.row_mp aᵀ (by rw [Matrix.det_transpose]; exact ha))
  have h3 := Dx2.SL.swap_mp j (2 * ρ + k + 1)
  have e : (fun y : Fin (2 * ρ + k + 1) → Fin j → ℂ => Matrix.of.symm (a * Matrix.of y)) =
      (fun (y : Fin j → Fin (2 * ρ + k + 1) → ℂ) (p : Fin (2 * ρ + k + 1)) (i : Fin j) => y i p) ∘
        (fun (y : Fin j → Fin (2 * ρ + k + 1) → ℂ) (i : Fin j) => Matrix.vecMul (y i) aᵀ) ∘
          (fun (y : Fin (2 * ρ + k + 1) → Fin j → ℂ) (i : Fin j) (p : Fin (2 * ρ + k + 1)) => y p i) := by
    funext y p i
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm]
  rw [e]; exact h3.comp (h2.comp h1)
end Formalism.FourierDecayAlt.P.PBM
