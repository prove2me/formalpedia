-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RvB.wl_es
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:06:38.999205+00:00
-- url     : https://prove2.me/submissions/669aca8a-3e13-4d7b-8da1-fad0bfefa80f

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_f3.hex_a7.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_eI_ne_esI
import Theorems.hex_67.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_eI_inj
import Theorems.hex_31.hex_2b.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_esI_inj
import Theorems.hex_3b.hex_91.Thm_Formalism_FourierDecayAlt_P_CutMP_RvB_w1_mulVec_bvec_esI
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_7f.hex_d3.Thm_Formalism_FourierDecayAlt_P_Qx3_reflection_fixes_basis_vector
import Theorems.hex_fd.hex_77.Thm_Formalism_FourierDecayAlt_P_Qx4_eI_inj
import Theorems.hex_5e.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx4_eI_ne_esI
import Theorems.hex_8e.hex_7c.Thm_Formalism_FourierDecayAlt_P_Qx4_esI_inj
import Theorems.hex_59.hex_67.Thm_Formalism_FourierDecayAlt_P_Qx4_w1_mulVec_bvec_esI
import Theorems.hex_f5.hex_8b.Thm_Formalism_FourierDecayAlt_P_Qx7_eI_inj
import Theorems.hex_10.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx7_eI_ne_esI
import Theorems.hex_6d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx7_esI_inj
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_52.hex_f9.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_eI_inj
import Theorems.hex_e0.hex_a8.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_esI_inj
import Theorems.hex_c4.hex_03.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_reflection_fixes_basis_vector
import Theorems.hex_61.hex_b2.Thm_PI_IsotropicReflections_eI_ne_esI
import Theorems.hex_3b.hex_f8.Thm_PI_IsotropicReflections_reflection_fixes_basis_vector
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_cc.hex_08.Thm_PI_QnWCellW_eI_ne_esI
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RvB
theorem _root_.solution (c : Fin r → ℂ) (L : List (Fin r)) (hL : L.Nodup) (a : Fin r) :
    (L.map fun b => Q.w1 k r b (c b)).prod *ᵥ bvec (esI k r a) =
      if a ∈ L then (star (c a))⁻¹ • bvec (eI k r a) else bvec (esI k r a) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih hL.2]
    by_cases hab : a = b
    · subst hab
      rw [if_neg hL.1, w1_mulVec_bvec_esI, if_pos List.mem_cons_self]
    · have hmem : (a ∈ b :: L) ↔ a ∈ L := by simp [hab]
      by_cases h1 : a ∈ L
      · rw [if_pos h1, if_pos (hmem.2 h1), Matrix.mulVec_smul, Formalism.FourierDecayAlt.P.Qx3.reflection_fixes_basis_vector b _
          (fun h => hab (eI_inj h)) (fun h => eI_ne_esI a b h)]
      · rw [if_neg h1, if_neg (fun h => h1 (hmem.1 h)), Formalism.FourierDecayAlt.P.Qx3.reflection_fixes_basis_vector b _
          (fun h => eI_ne_esI b a h.symm) (fun h => hab (esI_inj h))]
end Formalism.FourierDecayAlt.P.CutMP.RvB
