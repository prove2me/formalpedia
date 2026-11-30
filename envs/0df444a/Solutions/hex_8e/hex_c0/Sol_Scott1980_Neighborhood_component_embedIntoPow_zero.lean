-- Prove2me | solution 1 for Scott1980.Neighborhood.component_embedIntoPow_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:12:46.824506+00:00
-- url     : https://prove2.me/submissions/11ed1261-95b4-4bac-b283-38d4ccc47e06

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Theorems.hex_39.hex_2f.Thm_Scott1980_Neighborhood_toElementMap_embedIntoPow
import Theorems.hex_95.hex_a2.Thm_Scott1980_Neighborhood_Exercise511_head_apply
import Theorems.hex_86.hex_be.Thm_Scott1980_Neighborhood_Exercise511_head_push
attribute [local simp] Scott1980.Neighborhood.Exercise511.head_apply



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood
theorem _root_.solution (x : V.Element) :
    component ((embedIntoPow V).toElementMap x) 0 = x := by
  rw [toElementMap_embedIntoPow, ← head_apply, head_push]
end Scott1980.Neighborhood
