-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.inverse_alpha_left_minus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:46.854661+00:00
-- url     : https://prove2.me/submissions/7fde48ad-96e5-4fb3-9f40-1d129a77d88c

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_f0.hex_88.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_alJ_eq
import Theorems.hex_19.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_det_Mr_lower
import Theorems.hex_ea.hex_4f.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_herm_uh
import Theorems.hex_f5.hex_a5.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_eI_val
import Theorems.hex_2d.hex_cd.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_nset_wv
import Theorems.hex_99.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_A_uh
import Theorems.hex_c8.hex_c3.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_A_inv
import Theorems.hex_5f.hex_32.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_h_wv
import Theorems.hex_84.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_RInvCB_A0_eq_herm_mulVec_bvec_wv
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_93.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_uh
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_4b.hex_37.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_eI_val
import Theorems.hex_c6.hex_4b.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_eI_val
import Theorems.hex_8f.hex_77.Thm_Formalism_FourierDecayAlt_Q_TInvW_herm_uh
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
open RInvCB
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution : RInvAlphaLeftM := by
  intro k r z h m g hz hh hm _ J
  rw [alJ_eq, alJ_eq]
  apply det_Mr_lower (d := fun p i => star ((m *ᵥ wv k r z p) i))
  intro p hp
  funext q
  have e : A0 k r z (h⁻¹ * m⁻¹ * g) p q = herm (Hpk k r) (g *ᵥ bvec q) (m *ᵥ wv k r z p) := by
    rw [A0_eq_herm_mulVec_bvec_wv]
    show herm (Hpk k r) ((h⁻¹ * m⁻¹ * g) *ᵥ bvec q) (wv k r z p) = _
    rw [← Matrix.mulVec_mulVec, herm_uh (A_uh hh hm), A_inv hh hm, ← Matrix.mulVec_mulVec, h_wv hh]
  rw [e]
  conv_lhs => rw [nset_wv hz hm hp]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A0_eq_herm_mulVec_bvec_wv]
  unfold herm
  rw [star_add, add_dotProduct, star_sum, sum_dotProduct]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [star_smul, smul_dotProduct, smul_eq_mul]
  by_cases hi : i.val < p.val
  · have hi' : i.val < r := by omega
    rw [if_pos hi, if_pos hi, show wv k r z i = bvec i by simp only [wv, dif_pos hi', eI_val i hi']]
  · rw [if_neg hi, if_neg hi, star_zero, zero_mul, zero_mul]
end Formalism.FourierDecayAlt.P.CutMP
