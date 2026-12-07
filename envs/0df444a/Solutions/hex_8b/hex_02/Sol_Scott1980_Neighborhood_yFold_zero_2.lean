-- Prove2me | solution 2 for Scott1980.Neighborhood.yFold_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:30:43.88816+00:00
-- url     : https://prove2.me/submissions/264c7171-88fa-4d4e-a165-ce0d0d5be833

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
theorem solution (n : ℕ) : yFold P n 0 = Nat.pair 0 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
