-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.lowW_sigQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:10.968717+00:00
-- url     : https://prove2.me/submissions/c96d45a8-7961-496f-9bdf-7460e7ba8456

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
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_5b.hex_17.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_cc
import Theorems.hex_bc.hex_1d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_cn
import Theorems.hex_18.hex_14.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_nc
import Theorems.hex_7b.hex_4f.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_nn
import Theorems.hex_6a.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_cc
import Theorems.hex_1c.hex_e6.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_cn
import Theorems.hex_60.hex_9e.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_nc
import Theorems.hex_ff.hex_89.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_one_nn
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
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (v : U.LW (sigQ σh σb) → ℂ) :
    U.lowW (sigQ σh σb) v = U.blk2 (U.lowW σh (v1 σh σb v)) 0 (Am σh σb v) (U.lowW σb (v2 σh σb v)) := by
  ext a b
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      rw [Dx2.SL.b_cc]
      simp only [U.lowW, Matrix.add_apply, Matrix.of_apply, Dx2.SL.one_cc]
      congr 1
      by_cases h : j < i ∧ σh.symm j < σh.symm i
      · have h' : Fin.castAdd s j < Fin.castAdd s i ∧
            (sigQ σh σb).symm (Fin.castAdd s j) < (sigQ σh σb).symm (Fin.castAdd s i) := by
          rw [sigQ_symm_castAdd, sigQ_symm_castAdd]; exact h
        rw [dif_pos h, dif_pos h']; rfl
      · have h' : ¬ (Fin.castAdd s j < Fin.castAdd s i ∧
            (sigQ σh σb).symm (Fin.castAdd s j) < (sigQ σh σb).symm (Fin.castAdd s i)) := by
          rw [sigQ_symm_castAdd, sigQ_symm_castAdd]; exact h
        rw [dif_neg h, dif_neg h']
    | right j =>
      rw [Dx2.SL.b_cn]
      simp only [U.lowW, Matrix.add_apply, Matrix.of_apply, Dx2.SL.one_cn, Matrix.zero_apply, zero_add]
      rw [dif_neg]; intro h; have : p + j.val < i.val := h.1; omega
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      rw [Dx2.SL.b_nc]
      simp only [U.lowW, Matrix.add_apply, Matrix.of_apply, Dx2.SL.one_nc, zero_add]
      have h' : Fin.castAdd s j < Fin.natAdd p i ∧
          (sigQ σh σb).symm (Fin.castAdd s j) < (sigQ σh σb).symm (Fin.natAdd p i) := by
        refine ⟨show j.val < p + i.val by omega, ?_⟩
        rw [sigQ_symm_castAdd, sigQ_symm_natAdd]
        show (σh.symm j).val < p + (σb.symm i).val
        have := (σh.symm j).isLt; omega
      rw [dif_pos h']; rfl
    | right j =>
      rw [Dx2.SL.b_nn]
      simp only [U.lowW, Matrix.add_apply, Matrix.of_apply, Dx2.SL.one_nn]
      congr 1
      by_cases h : j < i ∧ σb.symm j < σb.symm i
      · have h' : Fin.natAdd p j < Fin.natAdd p i ∧
            (sigQ σh σb).symm (Fin.natAdd p j) < (sigQ σh σb).symm (Fin.natAdd p i) := by
          rw [sigQ_symm_natAdd, sigQ_symm_natAdd]
          exact ⟨show p + j.val < p + i.val by have : j.val < i.val := h.1; omega,
            show p + (σb.symm j).val < p + (σb.symm i).val by
              have : (σb.symm j).val < (σb.symm i).val := h.2; omega⟩
        rw [dif_pos h, dif_pos h']; rfl
      · have h' : ¬ (Fin.natAdd p j < Fin.natAdd p i ∧
            (sigQ σh σb).symm (Fin.natAdd p j) < (sigQ σh σb).symm (Fin.natAdd p i)) := by
          rw [sigQ_symm_natAdd, sigQ_symm_natAdd]
          rintro ⟨h1, h2⟩
          apply h
          exact ⟨show j.val < i.val by have : p + j.val < p + i.val := h1; omega,
            show (σb.symm j).val < (σb.symm i).val by
              have : p + (σb.symm j).val < p + (σb.symm i).val := h2; omega⟩
        rw [dif_neg h, dif_neg h']
end Formalism.FourierDecayAlt.P.PBJ.Fub
