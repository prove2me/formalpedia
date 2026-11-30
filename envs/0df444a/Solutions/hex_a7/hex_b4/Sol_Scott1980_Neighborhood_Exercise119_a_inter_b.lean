-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise119.a_inter_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:58:42.752858+00:00
-- url     : https://prove2.me/submissions/4af84f02-733e-4a47-9099-479133a8f1cc

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_2a.hex_6e.Def_Scott1980_Neighborhood_Exercise119
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise119
open Scott1980.Neighborhood
namespace Scott1980.Neighborhood.Exercise119
theorem _root_.solution : a ∩ b = ({1} : Set Tok) := by ext x; fin_cases x <;> simp [a, b]
end Scott1980.Neighborhood.Exercise119
