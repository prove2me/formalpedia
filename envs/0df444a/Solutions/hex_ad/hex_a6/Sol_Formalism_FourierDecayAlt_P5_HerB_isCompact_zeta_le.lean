-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.isCompact_zeta_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:23:54.09405+00:00
-- url     : https://prove2.me/submissions/6b3c0441-eae0-46a5-9b31-9c5032da8143

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_98.hex_7b.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_entry_le
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_b7.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx5_Glev_closed
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8b.hex_a7.Thm_Formalism_FourierDecayAlt_P_Qx8_zetaL_contDiff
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
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z')
    (ε R : ℝ) :
    IsCompact {g : Mx k r | g ∈ Glev k r (Fin.last r) ∧ ε ≤ GGl k r z z' g ∧
      ‖zetaL k r z z' (Fin.last r) g‖ ≤ R} := by
  have hbox : IsCompact (Set.pi Set.univ fun p : Fin (2 * r + k + 1) =>
      Set.pi Set.univ fun q : Fin (2 * r + k + 1) => Metric.closedBall (0 : ℂ) (bnd z z' p q R)) :=
    isCompact_univ_pi fun p => isCompact_univ_pi fun q => isCompact_closedBall _ _
  have hcl : IsClosed {g : Mx k r | g ∈ Glev k r (Fin.last r) ∧ ε ≤ GGl k r z z' g ∧
      ‖zetaL k r z z' (Fin.last r) g‖ ≤ R} :=
    (Formalism.FourierDecayAlt.P.Qx5.Glev_closed (Fin.last r)).inter
      ((isClosed_le continuous_const (Formalism.FourierDecayAlt.P.Qx5.GGl_continuous k r z z')).inter
        (isClosed_le (continuous_norm.comp (Formalism.FourierDecayAlt.P.Qx5.zetaL_contDiff k r z z' (Fin.last r)).continuous)
          continuous_const))
  refine hbox.of_isClosed_subset hcl ?_
  rintro g ⟨hg, -, hR⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun p q => norm_entry_le z z' hz hz' hT hT' hg R hR p q
end Formalism.FourierDecayAlt.P5.HerB
