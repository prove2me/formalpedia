-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.HatData.good_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:23:14.750714+00:00
-- url     : https://prove2.me/submissions/7e2e7f7a-2401-409f-8972-a01c889450c1

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_21.hex_a0.Thm_Formalism_FourierDecayAlt_P_Qx2_good_zero
import Theorems.hex_c6.hex_e2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_zero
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
open Formalism.FourierDecayAlt.P.Qx6.HatData
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {H : HatData X}
namespace Formalism.FourierDecayAlt.P.Qx6.HatData
theorem _root_.solution {ι : Type*} (s : Finset ι) {T : ι → X → X} (hT : ∀ j ∈ s, H.Good (T j)) :
    H.Good (fun x => ∑ j ∈ s, T j x) := by
  classical
  revert hT
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact good_zero
  · intro j s hj ih hT
    simp only [Finset.sum_insert hj]
    exact (hT j (Finset.mem_insert_self j s)).add (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))
end Formalism.FourierDecayAlt.P.Qx6.HatData
