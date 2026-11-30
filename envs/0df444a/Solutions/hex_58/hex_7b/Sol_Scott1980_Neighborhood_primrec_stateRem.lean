-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_stateRem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:11:48.244614+00:00
-- url     : https://prove2.me/submissions/bbe2acfd-2eef-455c-b20a-1f45443a0d69

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec stateRem := Nat.Primrec.left
end Scott1980.Neighborhood
