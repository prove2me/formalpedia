-- Prove2me | solution 1 for GreedyUniformity.vertexOrders_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:50:48.820819+00:00
-- url     : https://prove2.me/submissions/584fe1e5-b1c1-4ab4-bbb6-f5b3a988ff47

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution :
    (vertexOrders (V := V)).card = (Fintype.card V).factorial := by
  classical
  unfold vertexOrders
  rw [List.toFinset_card_of_nodup
    (List.nodup_permutations _ (Finset.nodup_toList _))]
  simpa using List.length_permutations (Finset.univ.toList : List V)
end GreedyUniformity
