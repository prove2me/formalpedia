-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.comp_self_iterElem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:26:09.120155+00:00
-- url     : https://prove2.me/submissions/246fdb38-69d8-4ba5-b7fb-3a9a6da07bb6

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
import Theorems.hex_0d.hex_45.Thm_Scott1980_Neighborhood_Exercise509_iterElem_succ
import Theorems.hex_63.hex_91.Thm_P2M_Scott1980_Neighborhood_ApproximableMap_iterElem_zero__97bfb190bd7e
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) (n : ℕ) :
    (f.comp f).iterElem n = f.iterElem (2 * n) := by
  induction n with
  | zero => rw [iterElem_zero', Nat.mul_zero, iterElem_zero']
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [iterElem_succ, ih, toElementMap_comp, h2, iterElem_succ, iterElem_succ]
end Scott1980.Neighborhood.ApproximableMap
