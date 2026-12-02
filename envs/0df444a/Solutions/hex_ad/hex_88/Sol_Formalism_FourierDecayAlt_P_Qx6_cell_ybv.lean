-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.cell_ybv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:17:40.781699+00:00
-- url     : https://prove2.me/submissions/a1196e13-5e07-492f-850e-828f669c7950

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_c5.hex_b1.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_first_basis
import Theorems.hex_bd.hex_7f.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_hpk_e
import Theorems.hex_c7.hex_07.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_herm_bvec
import Theorems.hex_7c.hex_1b.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_mulVec_bvec
import Theorems.hex_10.hex_4e.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_fvec
import Theorems.hex_ab.hex_57.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_posL_e
import Theorems.hex_28.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx6_lower_level_matrix_unit_entry
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_12.hex_9a.Thm_Formalism_FourierDecayAlt_P_Qx3_dd_e
import Theorems.hex_98.hex_ac.Thm_Formalism_FourierDecayAlt_P_Qx3_sw_es
import Theorems.hex_f0.hex_f6.Thm_Formalism_FourierDecayAlt_P_Qx3_weyl_cell_mul_apply
import Theorems.hex_e4.hex_e0.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_weyl_cell_mul_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_87.hex_10.Thm_PI_QnWCellW_weyl_cell_mul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (l : Fin r) (c : ℂ) {g₁ : Mx k r} (hg₁ : g₁ ∈ Glev k r l.succ)
    (j : Fin (mdim k r l.castSucc)) :
    ybv k r z l.castSucc (w1 k r l c * g₁) j = if j = e0 k l then c else 0 := by
  unfold ybv
  rw [cell_fvec, cell_herm_bvec, cell_hpk_e, cell_mulVec_bvec, Qx3.weyl_cell_mul_apply, Qx3.sw_es, Qx3.dd_e,
    lower_level_matrix_unit_entry l hg₁]
  by_cases h : j = e0 k l
  · subst h
    simp [level_position_first_basis]
  · have : posL k r l.castSucc j ≠ eI k r l := fun h' => h ((cell_posL_e l j).1 h')
    simp [h, this]
end Formalism.FourierDecayAlt.P.Qx6
