-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.omLong_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:43:21.320136+00:00
-- url     : https://prove2.me/submissions/b98d53f8-7321-4303-aacd-cf323b3f12f7

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_fe.hex_3c.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_muPi_eq
import Theorems.hex_cf.hex_f8.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_hMat_rev
import Theorems.hex_06.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_lowW_of_empty
import Theorems.hex_55.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_eU_apply
import Theorems.hex_b8.hex_60.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_eU_mp
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c9.hex_39.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_eU_apply
import Theorems.hex_8c.hex_67.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_cornerA_zero
import Theorems.hex_51.hex_49.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_cornerB_zero
import Theorems.hex_be.hex_c7.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_subS_one
import Theorems.hex_a9.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_supS_superSum
import Theorems.hex_94.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_zj_zero
import Theorems.hex_48.hex_ea.Thm_Formalism_FourierDecayAlt_P_G5_muPi_eq
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
theorem _root_.solution (β : ℂ) (n : ℕ) (z : ℂ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Φ : G.Mat (n + 1) → V) :
    G.OmLong β n Φ z = (((Real.toNNReal (‖β‖ / (2 * Real.pi)) ^ Fintype.card (G.UT (n + 1)) : NNReal) : ℝ) : ℂ) •
      U.PhiTop (p := n + 1) (s := 0) β (Fin.revPerm : Equiv.Perm (Fin (n + 1))) (fun _ => z) Φ
        (fun x => x.elim0) := by
  set σ : Equiv.Perm (Fin (n + 1)) := Fin.revPerm
  let g : (G.UT (n + 1) → ℂ) → V := fun u => G.psi β (G.superSum (G.upper u)) • Φ (G.ptLong (n + 1) z * G.upper u)
  have hfg : (fun η : U.XiH (n + 1) 0 σ => U.psiH β σ η • Φ (U.ZjH (p := n + 1) (s := 0) σ (fun _ => z) η (fun x => x.elim0))) =
      g ∘ eU σ := by
    funext η
    obtain ⟨⟨a0, b0⟩, v, u⟩ := η
    rw [Function.comp_apply, eU_apply]
    simp only [g, U.psiH, U.ZjH]
    rw [Dx2.SL.zj_zero]
    simp only [U.headH, lowW_of_empty σ v, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (Dx2.SL.isUnit_wP σ), Dx2.SL.subS_one, Dx2.SL.cornerA_zero, Dx2.SL.cornerB_zero,
      zero_add, add_zero, Dx2.SL.supS_superSum]
    congr 2
    rw [← hMat_rev (n + 1) z]
    rfl
  have hP : U.PhiTop (p := n + 1) (s := 0) β σ (fun _ => z) Φ (fun x => x.elim0) = ∫ u, g u := by
    unfold U.PhiTop
    rw [show U.muXiH (n + 1) 0 σ = volume from rfl, hfg]
    exact (eU_mp σ).integral_comp' g
  rw [hP]
  unfold G.OmLong
  rw [muPi_eq, integral_smul_nnreal_measure, NNReal.smul_def, ← Complex.coe_smul]
end Formalism.FourierDecayAlt.P.PBJ.Om
