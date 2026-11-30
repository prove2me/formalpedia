-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise218.kOut_hOut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:10:41.676578+00:00
-- url     : https://prove2.me/submissions/5c38af05-b2c7-4feb-8e86-5a04704d8334

import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_0c.hex_f5.Def_Scott1980_Neighborhood_Exercise218
import Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
import Theorems.hex_19.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_comp_rel
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_b2.hex_d7.Thm_Scott1980_Neighborhood_ApproximableMap_mem_toElementMap
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_6f.hex_71.Thm_Scott1980_Neighborhood_ExampleB_prepend_nil
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.comp_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_toElementMap
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
attribute [local simp] Scott1980.Neighborhood.ExampleB.prepend_nil
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise218
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap
namespace Scott1980.Neighborhood.Exercise218
theorem _root_.solution (σ : Str) : kOut (hOut σ) = σ := by
  induction σ with
  | nil => rfl
  | cons b t ih => simp only [hOut_cons, kOut_cons, ih]
end Scott1980.Neighborhood.Exercise218
