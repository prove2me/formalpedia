-- Prove2me | solution 2 for Scott1980.Neighborhood.pow_prod_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:28.193133+00:00
-- url     : https://prove2.me/submissions/35fb4d5a-01d3-4d84-b783-a0764109cb00

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Mathlib.Logic.Equiv.Nat
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
namespace Scott1980.Neighborhood
theorem _root_.solution (V : NeighborhoodSystem α) :
    prod (iterSys V) (iterSys V) ≅ᴰ iterSys V :=
  ⟨powProdOrderIso V⟩
end Scott1980.Neighborhood
