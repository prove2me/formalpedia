-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_Exercise516_iterElem_zero__fe099b7f9df4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:07:29.304506+00:00
-- url     : https://prove2.me/submissions/cca8f2f7-2ab9-43d8-98d4-c8b8e41adc06

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Theorems.hex_ca.hex_f9.Thm_Scott1980_Neighborhood_ApproximableMap_iterElem_eq_iterate


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution {α : Type*} {V : NeighborhoodSystem α} (f : ApproximableMap V V) :
    f.iterElem 0 = V.bot := by
  rw [iterElem_eq_iterate, Function.iterate_zero_apply]
end Scott1980.Neighborhood.Exercise516
