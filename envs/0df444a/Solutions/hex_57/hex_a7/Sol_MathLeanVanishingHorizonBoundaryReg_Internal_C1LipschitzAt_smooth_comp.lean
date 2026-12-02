-- Prove2me | solution 1 for MathLeanVanishingHorizonBoundaryReg.Internal.C1LipschitzAt.smooth_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T16:57:14.625948+00:00
-- url     : https://prove2.me/submissions/3aa211fa-263f-4d6e-9289-e2ea29002db3

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Definitions.hex_1e.hex_50.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Literature_C1Lipschitz
import Theorems.hex_0f.hex_ab.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_of_contDiff
import Theorems.hex_28.hex_ec.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_C1LipschitzAt_comp

open Filter Set Topology
open scoped ContDiff
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal

theorem solution {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E}
    (hg : ContDiff ℝ ∞ g) (hf : C1LipschitzAt f x) : C1LipschitzAt (g ∘ f) x :=
  C1LipschitzAt.comp (C1LipschitzAt.of_contDiff hg) hf
