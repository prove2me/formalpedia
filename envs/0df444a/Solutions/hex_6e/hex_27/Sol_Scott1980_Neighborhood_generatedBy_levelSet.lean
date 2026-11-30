-- Prove2me | solution 1 for Scott1980.Neighborhood.generatedBy_levelSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:56.734829+00:00
-- url     : https://prove2.me/submissions/b1244417-ece6-474e-8963-42c57acf0281

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Theorems.hex_95.hex_58.Thm_Scott1980_Neighborhood_generatedBy_biUnion_affine
import Theorems.hex_19.hex_78.Thm_Scott1980_Neighborhood_levelSet_eq_biUnion


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution (k m : ℕ) : GeneratedBy generator (levelSet k m) := by
  rw [levelSet_eq_biUnion]
  exact generatedBy_biUnion_affine k _ fun ℓ hℓ => (Finset.mem_filter.mp hℓ).1 |> Finset.mem_range.mp
end Scott1980.Neighborhood
