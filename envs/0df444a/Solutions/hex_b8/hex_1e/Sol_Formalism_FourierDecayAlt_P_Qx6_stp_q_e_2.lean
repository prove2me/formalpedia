-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Qx6.stp_q_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:48.740668+00:00
-- url     : https://prove2.me/submissions/d9ece65b-c0da-4f86-863c-19ef8ec39959

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_4f.hex_cd.Thm_Formalism_FourierDecayAlt_P_Qx6_qminor_cast
import Theorems.hex_9d.hex_d9.Thm_Formalism_FourierDecayAlt_P_Qx6_skip_first_basis_eq_embedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hD : IsOpen D) (u : ℂ) : qminor (E0 E l.castSucc hD) (skip1 (e0 k l)) (skip1 (e0 k l)) u =
    qminor (E0 E l.castSucc hD) (bS (v0 k l) (es0 k l)) (bS (v0 k l) (es0 k l)) u := by
  rw [skip_first_basis_eq_embedding k l, qminor_cast]
end Formalism.FourierDecayAlt.P.Qx6
