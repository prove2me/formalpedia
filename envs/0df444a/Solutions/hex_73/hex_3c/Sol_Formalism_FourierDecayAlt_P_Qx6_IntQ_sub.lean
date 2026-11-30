-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.IntQ.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:23:42.380494+00:00
-- url     : https://prove2.me/submissions/92fbe381-937b-4e74-b9c6-435c26d31b39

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
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (ρ : V₀ →ₗ[ℂ] V₁) (VL : Submodule ℂ V₀)
variable {ρ VL}
namespace Formalism.FourierDecayAlt.P.Qx6
namespace IntQ
theorem _root_.solution {T S : Module.End ℂ V₀} {T' S' : Module.End ℂ V₁} (h : IntQ ρ VL T T') (h' : IntQ ρ VL S S') :
    IntQ ρ VL (T - S) (T' - S') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine And.intro (fun F hF => VL.sub_mem (h1 F hF) (h1' F hF)) (fun F hF => ?_)
  show ρ (T F - S F) = T' (ρ F) - S' (ρ F)
  rw [map_sub, h2 F hF, h2' F hF]
end IntQ
end Formalism.FourierDecayAlt.P.Qx6
