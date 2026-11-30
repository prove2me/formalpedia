-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise115.flat_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:26.957848+00:00
-- url     : https://prove2.me/submissions/a663343f-c7e5-4e0b-bd92-afeb5cd1b300

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
import Theorems.hex_4e.hex_77.Thm_Scott1980_Neighborhood_NeighborhoodSystem_principal_injective


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise115
theorem _root_.solution : Function.Injective (fun n => flat.principal (flat_mem_singleton n)) := by
  intro n m h
  have := flat.principal_injective (flat_mem_singleton n) (flat_mem_singleton m) h
  exact Set.singleton_injective this
end Scott1980.Neighborhood.Exercise115
