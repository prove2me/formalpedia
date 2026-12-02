-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:19:35.613518+00:00
-- url     : https://prove2.me/submissions/f6c84d8b-47cc-40a3-9f75-ebd089a03da4

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz

set_option autoImplicit true
open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
namespace MathLeanVanishingHorizonBoundaryReg.Internal
namespace LipschitzNear
theorem _root_.solution {f : E → F} {g : E → G} {x : E}
    (hf : LipschitzNear f x) (hg : LipschitzNear g x) :
    LipschitzNear (fun y ↦ (f y, g y)) x := by
  obtain ⟨K, S, hS, hf⟩ := hf
  obtain ⟨L, T, hT, hg⟩ := hg
  exact ⟨max K L, S ∩ T, inter_mem hS hT,
    (hf.mono inter_subset_left).prodMk (hg.mono inter_subset_right)⟩
end LipschitzNear
end MathLeanVanishingHorizonBoundaryReg.Internal
