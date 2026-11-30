-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_inj__injective_8d4409ea172b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:47:18.022998+00:00
-- url     : https://prove2.me/submissions/bf3ae97b-7dcd-4e8c-af97-ebf963b7425b

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Definitions.hex_e4.hex_4d.Def_Scott1980_Neighborhood_Exercise318
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution {X X' : Set α} (h : (inj₀ X : Set (Option (α ⊕ β))) = inj₀ X') : X = X' :=
  Set.Subset.antisymm (inj₀_subset_inj₀.mp h.subset) (inj₀_subset_inj₀.mp h.symm.subset)
end Scott1980.Neighborhood
