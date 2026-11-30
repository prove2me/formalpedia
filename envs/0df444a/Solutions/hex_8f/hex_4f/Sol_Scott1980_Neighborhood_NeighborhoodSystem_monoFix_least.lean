-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.monoFix_least
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:05:39.659763+00:00
-- url     : https://prove2.me/submissions/fb3de333-d554-4dac-bb77-9fb63ff2c694

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Theorems.hex_eb.hex_12.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_le_preFix

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (f : V.Element → V.Element) {a : V.Element} (ha : f a ≤ a)
    {y : V.Element} (hy : f y = y) : monoFix f ha ≤ y :=
  monoFix_le_preFix f ha (le_of_eq hy)
end Scott1980.Neighborhood.NeighborhoodSystem
