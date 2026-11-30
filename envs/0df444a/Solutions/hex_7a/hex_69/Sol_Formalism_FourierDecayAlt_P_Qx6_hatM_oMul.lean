-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.hatM_oMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T17:25:04.905601+00:00
-- url     : https://prove2.me/submissions/72646c46-941d-4aa7-8286-77e2cffb0455

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_59.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_comp
import Theorems.hex_cd.hex_6a.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_add
import Theorems.hex_5e.hex_4a.Thm_Formalism_FourierDecayAlt_P_Qx6_oMul_eq
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {X : Type*} [AddCommGroup X] [Module ℂ X] (H : HatData X)
variable {H}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {M N : OM X} (hM : ∀ a b, H.Good (M a b)) (hN : ∀ a b, H.Good (N a b)) :
    hatM H (oMul M N) = hatM H M * hatM H N := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  show H.hat (oMul M N a b) = H.hat (M a 0) * H.hat (N 0 b) + H.hat (M a 1) * H.hat (N 1 b)
  rw [oMul_eq, HatData.hat_add ((hM a 0).comp (hN 0 b)) ((hM a 1).comp (hN 1 b)), HatData.hat_comp (hM a 0) (hN 0 b),
    HatData.hat_comp (hM a 1) (hN 1 b)]
end Formalism.FourierDecayAlt.P.Qx6
