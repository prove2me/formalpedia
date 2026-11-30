-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.reflection_maps_last_to_first_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:08:31.571128+00:00
-- url     : https://prove2.me/submissions/081a8d7b-8b57-4e73-a13c-59d5a924676a

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_7c.hex_1b.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_mulVec_bvec
import Theorems.hex_48.hex_0a.Thm_Formalism_FourierDecayAlt_P_Qx3_dd_es
import Theorems.hex_98.hex_ac.Thm_Formalism_FourierDecayAlt_P_Qx3_sw_es
import Theorems.hex_f7.hex_35.Thm_Formalism_FourierDecayAlt_P_Qx3_w1_apply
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
theorem _root_.solution (l : Fin r) (c : ℂ) :
    w1 k r l c *ᵥ bvec (esI k r l) = (star c)⁻¹ • bvec (eI k r l) := by
  funext p
  rw [cell_mulVec_bvec, Qx3.w1_apply, Qx3.sw_es, Qx3.dd_es]
  by_cases h : p = eI k r l
  · subst h
    simp [bvec]
  · simp [h, bvec]
end Formalism.FourierDecayAlt.P.Qx6
