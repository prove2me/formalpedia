-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.shearU_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:21:58.498319+00:00
-- url     : https://prove2.me/submissions/eafb2f35-97b8-4da8-bc8b-328161bf0b86

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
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
import Theorems.hex_90.hex_b7.Thm_Formalism_FourierDecayAlt_P_G5_det_upper
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_81.hex_f8.Thm_Formalism_FourierDecayAlt_P_Ux3_det_upper
import Theorems.hex_3f.hex_1c.Thm_Formalism_FourierDecayAlt_P_Ux6_det_upper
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
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution (n : ℕ) : MeasurePreserving (shearU n) volume volume := by
  have hrow : ∀ u : G.UT n → ℂ, MeasurePreserving (fun x : Fin n → ℂ => G.upper u *ᵥ x) volume volume := by
    intro u
    have h := Dx2.SL.row_mp (G.upper u)ᵀ (by rw [Matrix.det_transpose, Ux3.det_upper]; simp)
    have e : (fun x : Fin n → ℂ => Matrix.vecMul x (G.upper u)ᵀ) = fun x => G.upper u *ᵥ x := by
      funext x; rw [Matrix.vecMul_transpose]
    rwa [e] at h
  have hm : Measurable (Function.uncurry fun (u : G.UT n → ℂ) (x : Fin n → ℂ) => G.upper u *ᵥ x) :=
    ((Dx2.SL.cont_upper.comp continuous_fst).matrix_mulVec continuous_snd).measurable
  have h := (MeasurePreserving.id (volume : Measure (G.UT n → ℂ))).skew_product (μc := volume) (μd := volume) hm
    (Filter.Eventually.of_forall fun u => (hrow u).map_eq)
  exact h
end Formalism.FourierDecayAlt.P.PBJ.Om
