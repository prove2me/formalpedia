-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.double_sum_delta_collapse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:26.160494+00:00
-- url     : https://prove2.me/submissions/06348489-70d4-42d4-a5ce-c451e58fd93a

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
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
theorem _root_.solution {X : Type*} [AddCommGroup X] [Module ℂ X] {n : ℕ} (s : Fin n → Fin n → ℂ) (a b : Fin n)
    (α β : ℂ) (M : Fin n → Fin n → X) :
    (∑ i, ∑ j, (s i j * (if i = a then α else 0) * (if j = b then β else 0)) • M i j) =
      (s a b * α * β) • M a b := by
  rw [Fintype.sum_eq_single a, Fintype.sum_eq_single b]
  · simp
  all_goals
    intro x hx
    simp [hx]
end Formalism.FourierDecayAlt.P.Qx6
