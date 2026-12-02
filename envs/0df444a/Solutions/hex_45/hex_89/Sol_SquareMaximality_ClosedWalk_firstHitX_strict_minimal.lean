-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHitX_strict_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:34:59.07416+00:00
-- url     : https://prove2.me/submissions/79bc8840-0bd1-463d-8434-4e29374a1357

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Theorems.hex_53.hex_22.Thm_SquareMaximality_ClosedWalk_firstHitX_le_length
import Theorems.hex_61.hex_7c.Thm_SquareMaximality_ClosedWalk_firstHitX_minimal

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (ω : Word n) (k : ℤ)
    (hk : k ∈ visitedX ω) {t : ℕ} (ht : t < firstHitX ω k hk) :
    (position ω t).1 ≠ k := by
  intro hpos
  exact (Nat.not_le_of_lt ht) (firstHitX_minimal ω k hk
    (le_trans (Nat.le_of_lt ht) (firstHitX_le_length ω k hk)) hpos)
end SquareMaximality.ClosedWalk
