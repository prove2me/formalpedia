-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Qx6.double_skip_first_last_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:54.137121+00:00
-- url     : https://prove2.me/submissions/f7e30cfa-8252-4938-ae19-9b34352d84df

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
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
variable (k) {r : ℕ} (l : Fin r)
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution : skip2 (e0 k l) (es0 k l) = v0 k l ∘ Fin.cast (by rw [mdim_eq]; rfl) := by
  funext j
  apply Fin.ext
  have hj : j.val < mdim k r l.succ := by
    have h1 := j.isLt
    have h2 := mdim_eq k l
    omega
  have hn : ¬ (j.val < (e0 k l).val) := by
    show ¬ (j.val < 0)
    omega
  have hlt : j.val + 1 < (es0 k l).val := by
    show j.val + 1 < mdim k r l.succ + 1
    omega
  simp only [Function.comp_apply, skip2, if_neg hn, if_pos hlt, v0, Fin.coe_cast]
end Formalism.FourierDecayAlt.P.Qx6
