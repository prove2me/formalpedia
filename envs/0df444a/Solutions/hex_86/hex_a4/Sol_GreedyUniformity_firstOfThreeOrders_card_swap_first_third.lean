-- Prove2me | solution 1 for GreedyUniformity.firstOfThreeOrders_card_swap_first_third
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:02:50.196771+00:00
-- url     : https://prove2.me/submissions/065b4564-66fa-43c5-942c-dd32576a910a

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Theorems.hex_08.hex_e9.Thm_GreedyUniformity_firstOfThreeOrders_swap_tail
public import Theorems.hex_80.hex_a7.Thm_GreedyUniformity_firstOfThreeOrders_card_swap_first_second

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (firstOfThreeOrders a b c).card =
      (firstOfThreeOrders c b a).card := by
  calc
    (firstOfThreeOrders a b c).card =
        (firstOfThreeOrders a c b).card := by
          rw [firstOfThreeOrders_swap_tail]
    _ = (firstOfThreeOrders c a b).card :=
      firstOfThreeOrders_card_swap_first_second
        (a := a) (b := c) (c := b) hac hab hbc.symm
    _ = (firstOfThreeOrders c b a).card := by
      rw [firstOfThreeOrders_swap_tail]
end GreedyUniformity
