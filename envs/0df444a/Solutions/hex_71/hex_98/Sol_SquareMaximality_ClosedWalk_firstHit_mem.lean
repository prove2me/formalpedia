-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHit_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:24:50.672542+00:00
-- url     : https://prove2.me/submissions/4c8d825d-3b88-41bc-890d-6de3b84923c4

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord n) (k : ℤ) (hk : k ∈ oneVisited γ) :
    firstHit γ k hk ∈ hitTimes γ k := by
  exact Finset.min'_mem _ _
end SquareMaximality.ClosedWalk
