-- Prove2me | solution 1 for Scott1980.Neighborhood.atomUEmpty_zero_or_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:00:25.877002+00:00
-- url     : https://prove2.me/submissions/07c28ab5-0526-4e63-9b82-807f60a315cf

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Theorems.hex_cb.hex_44.Thm_Scott1980_Neighborhood_datomDec_le_one

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (n k : ℕ) : atomUEmpty P n k = 0 ∨ atomUEmpty P n k = 1 := by
  have h := datomDec_le_one P (Nat.pair (atomUPos P n k) (atomUNeg P n k))
  unfold atomUEmpty
  omega
end Scott1980.Neighborhood
