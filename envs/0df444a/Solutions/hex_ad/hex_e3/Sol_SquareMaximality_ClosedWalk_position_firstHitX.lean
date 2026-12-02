-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.position_firstHitX
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:34:13.965514+00:00
-- url     : https://prove2.me/submissions/2fafed2c-96ef-46be-be51-b19ae71447cc

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Theorems.hex_9c.hex_38.Thm_SquareMaximality_ClosedWalk_firstHitX_mem

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (ω : Word n) (k : ℤ) (hk : k ∈ visitedX ω) :
    (position ω (firstHitX ω k hk)).1 = k :=
  (mem_xHitTimes.mp (firstHitX_mem ω k hk)).2
end SquareMaximality.ClosedWalk
