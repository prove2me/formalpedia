-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_pairSeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:20:28.859978+00:00
-- url     : https://prove2.me/submissions/1fcec980-35ae-4cec-8337-aa408af6ed57

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Mathlib.Tactic
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (U W : Set α) :
    V.interUpTo (pairSeq U W) 2 = V.master ∩ U ∩ W := by
  simp only [interUpTo_succ, interUpTo_zero, pairSeq]
  norm_num
end Scott1980.Neighborhood.NeighborhoodSystem
