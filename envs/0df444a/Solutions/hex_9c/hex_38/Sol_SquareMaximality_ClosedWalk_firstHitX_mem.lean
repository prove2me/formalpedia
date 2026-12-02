-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHitX_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:33:27.374696+00:00
-- url     : https://prove2.me/submissions/a4a2f7e4-6ae0-47b5-915f-93697b2eb2a2

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (ω : Word n) (k : ℤ) (hk : k ∈ visitedX ω) :
    firstHitX ω k hk ∈ xHitTimes ω k := Finset.min'_mem _ _
end SquareMaximality.ClosedWalk
