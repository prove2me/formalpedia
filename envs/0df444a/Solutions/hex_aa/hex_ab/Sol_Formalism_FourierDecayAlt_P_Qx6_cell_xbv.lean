-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.cell_xbv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:23.976882+00:00
-- url     : https://prove2.me/submissions/823f4316-b71a-45f0-af54-7c190cba2b93

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_65.hex_81.Thm_Formalism_FourierDecayAlt_P_Qx6_level_position_last_basis
import Theorems.hex_bd.hex_7f.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_hpk_e
import Theorems.hex_c7.hex_07.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_herm_bvec
import Theorems.hex_10.hex_4e.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_fvec
import Theorems.hex_b8.hex_a0.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_posL_es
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
theorem _root_.solution (z' : Fin (2 * r + k + 1) → ℂ) (l : Fin r) (j : Fin (mdim k r l.castSucc)) :
    xbv k r z' l.castSucc j = if j = es0 k l then 1 else 0 := by
  unfold xbv
  rw [cell_fvec, cell_herm_bvec, cell_hpk_e]
  by_cases h : j = es0 k l
  · subst h
    simp [level_position_last_basis, bvec]
  · have : posL k r l.castSucc j ≠ esI k r l := fun h' => h ((cell_posL_es l j).1 h')
    simp [h, this, bvec]
end Formalism.FourierDecayAlt.P.Qx6
