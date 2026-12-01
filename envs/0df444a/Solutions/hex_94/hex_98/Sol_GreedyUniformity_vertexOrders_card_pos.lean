-- Prove2me | solution 1 for GreedyUniformity.vertexOrders_card_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:52:01.967881+00:00
-- url     : https://prove2.me/submissions/9714d151-e635-4028-88ed-2ea8914ea3bc

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_64.hex_c4.Thm_GreedyUniformity_vertexOrders_card

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution :
    0 < (vertexOrders (V := V)).card := by
  rw [vertexOrders_card]
  exact Nat.factorial_pos _
end GreedyUniformity
