-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.HatData.hat_foldr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:04:21.782095+00:00
-- url     : https://prove2.me/submissions/8e9cbd9e-e7ba-4478-9f8d-d6d450c5a283

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_a6.hex_97.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_foldr
import Theorems.hex_43.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_good_foldr
import Theorems.hex_59.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_comp
import Theorems.hex_98.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_id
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
theorem _root_.solution (L : List (X → X)) (hL : ∀ T ∈ L, H.Good T) :
    H.hat (fun x => L.foldr (fun T h => T h) x) = (L.map H.hat).prod := by
  induction L with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.prod_nil]
    exact hat_id
  | cons T L ih =>
    have hL' : ∀ S ∈ L, H.Good S := fun S hS => hL S (by simp [hS])
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [hat_comp (hL T (by simp)) (good_foldr L hL'), ih hL']
end Formalism.FourierDecayAlt.P.Qx6.HatData
