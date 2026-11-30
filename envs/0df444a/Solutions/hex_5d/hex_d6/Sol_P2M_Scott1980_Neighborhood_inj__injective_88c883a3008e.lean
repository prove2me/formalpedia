-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_inj__injective_88c883a3008e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:47:45.155152+00:00
-- url     : https://prove2.me/submissions/d9b6e756-b5c6-48fa-896b-a9bcd5f449b5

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
theorem _root_.solution {Y Y' : Set β} (h : (inj₁ Y : Set (Option (α ⊕ β))) = inj₁ Y') : Y = Y' :=
  Set.Subset.antisymm (inj₁_subset_inj₁.mp h.subset) (inj₁_subset_inj₁.mp h.symm.subset)
end Scott1980.Neighborhood
