-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RInvCB.det_Mr_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:35:55.503336+00:00
-- url     : https://prove2.me/submissions/359324da-ef70-470c-9e58-5f087039ec19

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_76.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_perm
import Theorems.hex_7d.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_zero
import Theorems.hex_6d.hex_84.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_expand
import Theorems.hex_3b.hex_f2.Thm_AAInvW_det_transpose_apply
import Theorems.hex_08.hex_c5.Thm_AAInvW_grouping
import Theorems.hex_e2.hex_cc.Thm_AAInvW_not_inj
import Theorems.hex_80.hex_46.Thm_AAInvW_strictMono_val_iff
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RInvCB
theorem _root_.solution (R0 : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ)
    (c : Fin (r + k) → Fin (2 * r + k + 1) → ℂ) :
    (Mr k r R0 (fun l => ∑ j, c l j • bvec j)).det =
      ∑ J ∈ jSetR k r, (Matrix.of fun l l' => c l (J l')).det * (Mr k r R0 (fun l => bvec (J l))).det := by
  classical
  rw [det_Mr_expand]
  have hF : ∀ (d : Fin (r + k) → Fin (2 * r + k + 1)) (τ : Equiv.Perm (Fin (r + k))),
      (Mr k r R0 (fun l => bvec ((d ∘ τ) l))).det =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * (Mr k r R0 (fun l => bvec (d l))).det := by
    intro d τ
    exact det_Mr_perm R0 (fun l => bvec (d l)) τ
  have hF0 : ∀ d : Fin (r + k) → Fin (2 * r + k + 1), ¬ Function.Injective d →
      (Mr k r R0 (fun l => bvec (d l))).det = 0 := by
    intro d hd
    obtain ⟨i, j, hne, hij⟩ := AAInvW.not_inj hd
    exact det_Mr_zero R0 _ hne (by simp [hij])
  have hgr := AAInvW.grouping (A := ℂ) (fun i : Fin (2 * r + k + 1) => i.val) Fin.val_injective
    (fun d => (Mr k r R0 (fun l => bvec (d l))).det) hF hF0 (fun J => ∏ l, c l (J l))
  simp only [smul_eq_mul] at hgr
  rw [hgr, jSetR, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  have hiff := AAInvW.strictMono_val_iff C
  by_cases hC : StrictMono C
  · rw [if_pos (hiff.mpr hC), if_pos hC]
    congr 1
    rw [AAInvW.det_transpose_apply]
    rfl
  · rw [if_neg (fun h => hC (hiff.mp h)), if_neg hC]
end Formalism.FourierDecayAlt.P.CutMP.RInvCB
