-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_bracket_interUpTo_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:24:32.162366+00:00
-- url     : https://prove2.me/submissions/420e581e-c113-4d33-95ba-83307fde77c7

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
import Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121
import Theorems.hex_7a.hex_1b.Thm_Scott1980_Neighborhood_NeighborhoodSystem_bracket_nonempty_iff
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_c8.hex_59.Thm_Scott1980_Neighborhood_NeighborhoodSystem_consistent_iff_interUpTo_mem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (X : ℕ → Set α) {n : ℕ}
    (hX : ∀ i, i < n → V.mem (X i)) :
    V.Consistent X n ↔ (V.bracket (V.interUpTo X n)).Nonempty := by
  rw [V.consistent_iff_interUpTo_mem X hX]
  exact V.bracket_nonempty_iff.symm
end Scott1980.Neighborhood.NeighborhoodSystem
