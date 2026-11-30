-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_PBJ_Fub_fa_mp__60cfeb385a26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:38:10.962425+00:00
-- url     : https://prove2.me/submissions/8c2a4a60-55ec-40e7-afdc-bf2aeef8ffcb

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_52.hex_19.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_reindex_mp
import Theorems.hex_91.hex_46.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_row_mp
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
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (τ : Equiv.Perm (Fin s)) (N : Matrix (Fin p) (Fin p) ℂ) (hN : Complex.normSq N.det = 1) :
    MeasurePreserving (fun y : Fin s → Fin p → ℂ => Matrix.of.symm (U.wP τ * Matrix.of y * N)) volume volume := by
  have h1 := Dx2.SL.reindex_mp (X := Fin p → ℂ) τ
  have h2 : MeasurePreserving (fun (y : Fin s → Fin p → ℂ) (i : Fin s) => Matrix.vecMul (y i) N) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume) (f := fun _ x => Matrix.vecMul x N)
      (fun _ => Dx2.SL.row_mp N hN)
  have e : (fun y : Fin s → Fin p → ℂ => Matrix.of.symm (U.wP τ * Matrix.of y * N)) =
      (fun (y : Fin s → Fin p → ℂ) (i : Fin s) => Matrix.vecMul (y i) N) ∘
        (fun (y : Fin s → Fin p → ℂ) (i : Fin s) => y (τ i)) := by
    funext y i j
    simp only [Function.comp, Matrix.of_symm_apply, Matrix.mul_assoc]
    simp [U.wP, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  rw [e]; exact h2.comp h1
end Formalism.FourierDecayAlt.P.PBJ.Fub
