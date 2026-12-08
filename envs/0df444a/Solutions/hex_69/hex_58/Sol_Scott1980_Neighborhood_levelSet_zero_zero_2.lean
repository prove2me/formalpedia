-- Prove2me | solution 2 for Scott1980.Neighborhood.levelSet_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:15.84015+00:00
-- url     : https://prove2.me/submissions/0bfefea1-fbf3-4136-a500-3b277ffc8bf6

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_e3.hex_8a.Def_Scott1980_Neighborhood_Exercise812g1b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem
theorem solution : levelSet 0 0 = ∅ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold levelSet; first | rfl | simp_all | ring | omega | grind | aesop)
