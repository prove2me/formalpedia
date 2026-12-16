-- Prove2me | solution 1 for Sublemma.Analysis.LinearProjection.norm_lift
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:46:30.488381+00:00
-- url     : https://prove2.me/submissions/b021c69e-3388-498e-a5ae-dca7a80489bd

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_6c.hex_3d.Def_Sublemma_Analysis_LinearProjection_defs
namespace Sublemma.Analysis.LinearProjection
theorem _root_.solution {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (v : EuclideanSpace 𝕜 (Fin n)) : ‖lift v‖ = ‖v‖ := by
  simp [EuclideanSpace.norm_eq, lift, Fin.sum_univ_castSucc]
end Sublemma.Analysis.LinearProjection
