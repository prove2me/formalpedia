-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHitX_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:33:28.052024+00:00
-- url     : https://prove2.me/submissions/9a5cce29-dee7-4694-829c-d727dd135932

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (ω : Word n) (k : ℤ) (hk : k ∈ visitedX ω)
    {t : ℕ} (ht : t ≤ n) (hpos : (position ω t).1 = k) : firstHitX ω k hk ≤ t :=
  Finset.min'_le _ t (mem_xHitTimes.mpr ⟨ht, hpos⟩)
end SquareMaximality.ClosedWalk
