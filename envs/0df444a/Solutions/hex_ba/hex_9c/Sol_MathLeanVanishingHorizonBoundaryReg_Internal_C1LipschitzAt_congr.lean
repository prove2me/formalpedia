-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:20:00.946709+00:00
-- url     : https://prove2.me/submissions/ff398680-b7b5-4e04-87f9-b4da3d1671bc

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz
import Theorems.hex_cb.hex_16.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_LipschitzNear_congr

set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
namespace MathLeanVanishingHorizonBoundaryReg.Internal
namespace C1LipschitzAt
theorem _root_.solution {f g : E → F} {x : E} (hf : C1LipschitzAt f x)
    (h : f =ᶠ[𝓝 x] g) : C1LipschitzAt g x :=
  ⟨hf.contDiffAt.congr_of_eventuallyEq h.symm, hf.derivative.congr h.fderiv⟩
end C1LipschitzAt
end MathLeanVanishingHorizonBoundaryReg.Internal
