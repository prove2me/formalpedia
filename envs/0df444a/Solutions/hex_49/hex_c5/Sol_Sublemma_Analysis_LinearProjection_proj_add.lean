-- Prove2me | solution 1 for Sublemma.Analysis.LinearProjection.proj_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:46:17.343483+00:00
-- url     : https://prove2.me/submissions/5ac79d45-e654-4f41-b4a4-4fd53f792e0b

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs
namespace Sublemma.Analysis.LinearProjection
theorem _root_.solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (x y : EuclideanSpace 𝕜 (Fin (n + 1))) : proj (x + y) = proj x + proj y := by
  ext i
  simp [proj]
end Sublemma.Analysis.LinearProjection
