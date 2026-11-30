-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.cell_yv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:32:28.829861+00:00
-- url     : https://prove2.me/submissions/2702c093-5eb7-4c15-a443-7156f82d38bc

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_65.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_last_basis
import Theorems.hex_10.hex_4e.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_fvec
import Theorems.hex_b8.hex_a0.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_posL_es
import Theorems.hex_b5.hex_4c.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_inv
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (l : Fin r) {c : ℂ} (hc : c ≠ 0) {g₁ : Mx k r}
    (hg₁ : g₁ ∈ Glev k r l.succ) (j : Fin (mdim k r l.castSucc)) :
    yv k r z l.castSucc (w1 k r l c * g₁) j = if j = es0 k l then star c else 0 := by
  unfold yv
  rw [cell_fvec, cell_inv l hc hg₁]
  by_cases h : j = es0 k l
  · subst h
    simp [level_position_last_basis, bvec]
  · have : posL k r l.castSucc j ≠ esI k r l := fun h' => h ((cell_posL_es l j).1 h')
    simp [h, this, bvec]
end Formalism.FourierDecayAlt.P.Qx6
