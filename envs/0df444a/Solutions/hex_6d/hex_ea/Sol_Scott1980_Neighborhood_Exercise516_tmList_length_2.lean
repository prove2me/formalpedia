-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.tmList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:47:04.111635+00:00
-- url     : https://prove2.me/submissions/ed9e22b4-eba1-41a2-bc9f-006f11bbb85f

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (n : ℕ) : (tmList n).length = n := by
  rw [tmList, List.length_map, List.length_range]
end Scott1980.Neighborhood.Exercise516
