-- Prove2me | solution 1 for Scott1980.Neighborhood.atomUCode_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:11:00.907308+00:00
-- url     : https://prove2.me/submissions/1d7ba01b-4c74-4341-9fe5-0b9234852512

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (n k : ℕ) : U.mem (UX (atomUCode P n k)) := U_mem_UX _
end Scott1980.Neighborhood
