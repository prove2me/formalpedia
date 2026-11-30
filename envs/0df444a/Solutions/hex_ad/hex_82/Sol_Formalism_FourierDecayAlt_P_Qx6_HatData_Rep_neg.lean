-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.HatData.Rep.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:24:26.841222+00:00
-- url     : https://prove2.me/submissions/6d9d37e0-ac09-4163-af4b-091568abc451

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_7b.hex_09.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_neg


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
open Formalism.FourierDecayAlt.P.Qx6.HatData
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {H : HatData X}
namespace Formalism.FourierDecayAlt.P.Qx6.HatData
namespace Rep
theorem _root_.solution {T : X → X} {b : Module.End ℂ H.V} (h : Rep H T b) : Rep H (fun x => -T x) (-b) := by
  obtain ⟨h1, h2⟩ := h
  exact And.intro h1.neg (by rw [hat_neg h1, h2])
end Rep
end Formalism.FourierDecayAlt.P.Qx6.HatData
