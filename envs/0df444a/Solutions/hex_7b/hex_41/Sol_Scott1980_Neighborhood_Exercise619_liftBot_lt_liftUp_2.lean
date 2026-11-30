-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise619.liftBot_lt_liftUp
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:17:19.836503+00:00
-- url     : https://prove2.me/submissions/60022837-7f1a-4a05-8e2a-89f67b48a041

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
theorem _root_.solution (x : D.Element) : liftBot D hD < liftUp (hD := hD) x  := by
  refine lt_of_le_of_ne ?_ ?_
  · intro W hW
    exact Or.inl hW
  · intro h
    have hm : (liftUp (hD := hD) x).mem (embBit false D.master) := Or.inr ⟨D.master, x.master_mem, rfl⟩
    rw [← h] at hm
    exact embF_ne_liftTokMaster (D := D) hm

