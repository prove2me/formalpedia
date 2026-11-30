-- Prove2me | solution 1 for Scott1980.Neighborhood.VX_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:20:22.714762+00:00
-- url     : https://prove2.me/submissions/c49475a4-4213-40cc-a547-af3fdf21c1eb

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_e3.hex_8a.Def_Scott1980_Neighborhood_Exercise812g1b
import Theorems.hex_69.hex_58.Thm_Scott1980_Neighborhood_levelSet_zero_zero

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : VX 0 = V.master := by
  have hc0 : canonIdx 0 = VmasterIdx :=
    canonIdx_eq_master_of_empty (by rw [Nat.unpair_zero]; exact levelSet_zero_zero)
  rw [← VX_canonIdx 0, hc0]
  exact VX_VmasterIdx
end Scott1980.Neighborhood
