-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.LipschitzNear.comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T16:19:35.089649+00:00
-- url     : https://prove2.me/submissions/02296873-3651-40bd-bcd8-d162cb359dea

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
theorem _root_.solution {f : E → F} {g : F → G} {x : E}
    (hg : LipschitzNear g (f x)) (hf : LipschitzNear f x)
    (hc : ContinuousAt f x) : LipschitzNear (g ∘ f) x := by
  obtain ⟨K, S, hS, hg⟩ := hg
  obtain ⟨L, T, hT, hf⟩ := hf
  exact ⟨K * L, T ∩ f ⁻¹' S, inter_mem hT (hc hS),
    hg.comp (hf.mono inter_subset_left) (fun _ h ↦ h.2)⟩
end LipschitzNear
end MathLeanVanishingHorizonBoundaryReg.Internal
