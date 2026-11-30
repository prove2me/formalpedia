-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.streamArrow_le_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:41.383934+00:00
-- url     : https://prove2.me/submissions/7ee47091-09ba-42c1-bba1-fb4772f5d7a7

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Theorems.hex_a7.hex_41.Thm_Scott1980_Neighborhood_Exercise722_prependMap_toElementMap
import Theorems.hex_f2.hex_6f.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_eq
import Theorems.hex_b4.hex_b0.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_le_of_toElementMap_le


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (σ : List Bool) :
    streamArrow σ ≤ mulElem (streamArrow σ) (streamArrow σ) := by
  apply fixElement_le_of_toElementMap_le
  have heq : (prependMap σ).toElementMap (mulElem (streamArrow σ) (streamArrow σ)) =
      mulElem (streamArrow σ) (streamArrow σ) := by
    rw [prependMap_toElementMap, ← mulElem_assoc, streamArrow_eq]
  exact le_of_eq heq
end Scott1980.Neighborhood.Exercise722
