-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.keep_qminor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:56:21.764073+00:00
-- url     : https://prove2.me/submissions/4c59db5b-698e-46c6-a57d-1cedbebb9049

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) {n t : ℕ}
    (E' : Fin n → Fin n → Module.End ℂ V) (h : ∀ a b, E' a b ∈ keepAlg W) (a b : Fin t → Fin n) (u : ℂ) :
    qminor E' a b u ∈ keepAlg W := by
  unfold qminor
  refine Subalgebra.sum_mem _ (fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
    (Subalgebra.list_prod_mem _ ?_))
  intro x hx
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  unfold Tm
  refine Subalgebra.add_mem _ ?_ (h _ _)
  split_ifs
  · exact Subalgebra.algebraMap_mem _ _
  · exact Subalgebra.zero_mem _
end Formalism.FourierDecayAlt.P.Qx6
