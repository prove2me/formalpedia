-- Prove2me | solution 1 for Scott1980.Neighborhood.ExampleB.prepend_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:33:52.164708+00:00
-- url     : https://prove2.me/submissions/775be680-9166-40c7-a928-09b4ef314b8c

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.ExampleB
theorem _root_.solution (X : Set Str) : prepend [] X = X := by
  ext w; simp [mem_prepend]
end Scott1980.Neighborhood.ExampleB
