-- Prove2me | solution 1 for Sublemma.Analysis.LinearProjection.proj_lift
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:46:23.556942+00:00
-- url     : https://prove2.me/submissions/7ffe6728-e7b1-4054-aea7-c18f492481d1

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs
namespace Sublemma.Analysis.LinearProjection
theorem _root_.solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) : proj (lift v) = v := by
  ext i
  simp [proj, lift]
end Sublemma.Analysis.LinearProjection
