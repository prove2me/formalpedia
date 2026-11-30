-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise619.liftUp_le_liftUp_iff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:17:20.422039+00:00
-- url     : https://prove2.me/submissions/31d546ea-71e8-42bd-837c-f010452375c4

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}
theorem _root_.solution {x y : D.Element} :
    liftUp (hD := hD) x ≤ liftUp (hD := hD) y ↔ x ≤ y  := by
  constructor
  · intro h X hX
    have h1 : (liftUp (hD := hD) x).mem (embBit false X) := Or.inr ⟨X, hX, rfl⟩
    rcases h _ h1 with h2 | ⟨Y, hY, h2⟩
    · exact absurd h2 (embF_ne_liftTokMaster (D := D))
    · rw [embBit_injective h2]; exact hY
  · intro h W hW
    rcases hW with h1 | ⟨X, hX, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨X, h X hX, rfl⟩

