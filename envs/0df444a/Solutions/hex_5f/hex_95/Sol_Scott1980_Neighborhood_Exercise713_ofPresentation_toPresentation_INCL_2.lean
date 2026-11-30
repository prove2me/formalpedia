-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise713.ofPresentation_toPresentation_INCL
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:13:24.972149+00:00
-- url     : https://prove2.me/submissions/ad866d95-f582-48af-bb67-b03e48e94ee5

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
import Mathlib.Tactic
set_option maxHeartbeats 1000000

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {V : NeighborhoodSystem α}
theorem _root_.solution (I : InclStructure) (n m : ℕ) :
    (ofPresentation I.toPresentation).INCL n m ↔ I.INCL n m  := by
  exact I.toNbhd_subset_iff

