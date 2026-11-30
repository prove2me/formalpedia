-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.InvEig.det_mw_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:36:27.241931+00:00
-- url     : https://prove2.me/submissions/18fef3d7-8d82-4bd8-8123-986694875e96

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_db.hex_8e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvEig
import Theorems.hex_0f.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_m_col_e
import Theorems.hex_d7.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_mw_X
import Theorems.hex_d7.hex_23.Thm_Formalism_FourierDecayAlt_P_CutMP_InvEig_mw_colX
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.InvEig
open Matrix
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.InvEig
theorem _root_.solution {z' : Fin (2 * r + k + 1) → ℂ} {w m : B.Mat k r} (hw : w ∈ UWset k r z')
    (hm : m ∈ Nset k r) : (m * w).det = (TV k r (m * w)).det := by
  classical
  rw [Matrix.twoBlockTriangular_det (m * w) (fun i => i.val < r) (fun i hi j hj => mw_X hw hm i j (by omega) hj)]
  have h1 : ((m * w).toSquareBlockProp (fun i => i.val < r)).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one (fun i _ => ?_)
      simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
      rw [mw_colX hw _ _ i.2, m_col_e hm i.1 i.1 i.2 le_rfl, if_pos rfl]
    · intro i j hij
      simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply]
      rw [mw_colX hw _ _ j.2, m_col_e hm j.1 i.1 j.2 (le_of_lt hij), if_neg]
      intro h; exact (ne_of_lt hij) (Subtype.ext h).symm
  have h2 : ((m * w).toSquareBlockProp (fun i => ¬ i.val < r)).det = (TV k r (m * w)).det := by
    rw [← Matrix.det_submatrix_equiv_self (eVEquiv k r)]
    rfl
  rw [h1, h2, one_mul]
end Formalism.FourierDecayAlt.P.CutMP.InvEig
