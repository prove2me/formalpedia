-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.ofPositive_isPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:24.173943+00:00
-- url     : https://prove2.me/submissions/846cbbcb-ebc6-43e4-829d-3667a2ae31f6

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
namespace NeighborhoodSystem
theorem _root_.solution {α : Type*} (mem : Set α → Prop)
    (master : Set α) (master_nonempty : master.Nonempty) (master_mem : mem master)
    (sub_master : ∀ {X : Set α}, mem X → X ⊆ master)
    (pos : ∀ ⦃X Y : Set α⦄, mem X → mem Y → (mem (X ∩ Y) ↔ (X ∩ Y).Nonempty)) :
    (NeighborhoodSystem.ofPositive mem master master_nonempty master_mem sub_master pos).IsPositive :=
  pos
end NeighborhoodSystem
end Scott1980.Neighborhood
