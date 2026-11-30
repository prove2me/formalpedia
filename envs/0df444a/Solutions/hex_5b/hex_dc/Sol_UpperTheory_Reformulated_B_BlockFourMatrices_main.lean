-- Prove2me | solution 1 for UpperTheory.Reformulated.B.BlockFourMatrices.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:34:38.921294+00:00
-- url     : https://prove2.me/submissions/08a7769e-33bc-49b1-aee2-8363e1098b4c

import Mathlib
import Definitions.hex_e8.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockFourMatrices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.BlockFourMatrices
theorem _root_.solution :
    ∀ {R S : Type} {m : ℕ} (f : R → S) (a b c d : Matrix (Fin m) (Fin m) R),
      (UpperTheory.Reformulated.B.BlockFourMatrices.blk4 a b c d).map f = UpperTheory.Reformulated.B.BlockFourMatrices.blk4 (a.map f) (b.map f) (c.map f) (d.map f) := by
  intro R S m f a b c d
  unfold UpperTheory.Reformulated.B.BlockFourMatrices.blk4
  rw [← Matrix.submatrix_map, Matrix.fromBlocks_map]
end UpperTheory.Reformulated.B.BlockFourMatrices
