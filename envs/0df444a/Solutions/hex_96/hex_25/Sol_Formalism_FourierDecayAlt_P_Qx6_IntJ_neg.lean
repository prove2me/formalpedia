-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.IntJ.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:35:21.671594+00:00
-- url     : https://prove2.me/submissions/f2ac9cbb-c550-4c12-a254-a640eb674a51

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
  (ρ : V₀ →ₗ[ℂ] V₁) (VL : Submodule ℂ V₀) (J₀ : V₀)
variable {ρ VL J₀}
namespace Formalism.FourierDecayAlt.P.Qx6
namespace IntJ
theorem _root_.solution {T : Module.End ℂ V₀} {T' : Module.End ℂ V₁} (h : IntJ ρ VL J₀ T T') :
    IntJ ρ VL J₀ (-T) (-T') := by
  obtain ⟨h1, h2⟩ := h
  refine And.intro (VL.neg_mem h1) ?_
  show ρ (-T J₀) = -T' (ρ J₀)
  rw [map_neg, h2]
end IntJ
end Formalism.FourierDecayAlt.P.Qx6
