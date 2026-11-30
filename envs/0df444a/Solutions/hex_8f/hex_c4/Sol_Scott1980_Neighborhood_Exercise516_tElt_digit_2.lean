-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise516.tElt_digit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:51.63913+00:00
-- url     : https://prove2.me/submissions/b6dcc65a-6baa-4962-b62e-4834a34d0a78

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Theorems.hex_3c.hex_cf.Thm_Scott1980_Neighborhood_Exercise516_tmList_succ
import Theorems.hex_66.hex_b8.Thm_Scott1980_Neighborhood_Exercise516_tmList_le_tElt

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution (n : ℕ) : strBot (tmList n ++ [tm n]) ≤ tElt := by
  have h := tmList_le_tElt (n + 1)
  rwa [tmList_succ] at h
end Scott1980.Neighborhood.Exercise516
