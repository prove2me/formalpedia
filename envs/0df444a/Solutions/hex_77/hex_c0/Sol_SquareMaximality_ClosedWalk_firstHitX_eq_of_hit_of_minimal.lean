-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHitX_eq_of_hit_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:35:09.941579+00:00
-- url     : https://prove2.me/submissions/29e67e83-5bec-40ac-b291-486efaef8143

import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
import Definitions.hex_90.hex_3d.Def_SquareMaximality_ClosedWalk_PlaneFirstHit
import Theorems.hex_ad.hex_e3.Thm_SquareMaximality_ClosedWalk_position_firstHitX
import Theorems.hex_61.hex_7c.Thm_SquareMaximality_ClosedWalk_firstHitX_minimal

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} (ω : Word n) (k : ℤ)
    (hk : k ∈ visitedX ω) (hσ : σ ≤ n) (hhit : (position ω σ).1 = k)
    (hmin : ∀ t < σ, (position ω t).1 ≠ k) : firstHitX ω k hk = σ := by
  apply Nat.le_antisymm
  · exact firstHitX_minimal ω k hk hσ hhit
  · by_contra hnot
    have hlt : firstHitX ω k hk < σ := by omega
    exact hmin _ hlt (position_firstHitX ω k hk)
end SquareMaximality.ClosedWalk
