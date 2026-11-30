-- Prove2me | solution 1 for Scott1980.Neighborhood.yFold_two_pow_found
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:15:05.656795+00:00
-- url     : https://prove2.me/submissions/60ef62ae-bff2-4fbf-9e5d-9addc8feffc6

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_22.hex_df.Thm_Scott1980_Neighborhood_exists_atomUEmpty_zero
import Theorems.hex_25.hex_3b.Thm_Scott1980_Neighborhood_yFold_found_iff

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (n : ℕ) : (yFold P n (2 ^ n)).unpair.1 = 1 :=
  (yFold_found_iff P n (2 ^ n)).mpr (exists_atomUEmpty_zero P n)
end Scott1980.Neighborhood
