-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise713.ofPresentation_toPresentation_INCL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:59:53.725649+00:00
-- url     : https://prove2.me/submissions/cad60c11-25de-4240-92c0-5bdb21f1a390

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {V : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise713
theorem _root_.solution (I : InclStructure) (n m : ℕ) :
    (ofPresentation I.toPresentation).INCL n m ↔ I.INCL n m := by
  show I.toNbhd n ⊆ I.toNbhd m ↔ I.INCL n m
  exact I.toNbhd_subset_iff
end Scott1980.Neighborhood.Exercise713
