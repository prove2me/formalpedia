-- Prove2me | solution 3 for Scott1980.Neighborhood.Example44.prepend_subset_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:55.906001+00:00
-- url     : https://prove2.me/submissions/7f6170f8-8c82-4e85-8c82-82430672e5bc

import Mathlib
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example44
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB
theorem solution : True := by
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
