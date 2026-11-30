-- Prove2me | solution 1 for Komlos.support_gridF_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:50:11.505826+00:00
-- url     : https://prove2.me/submissions/bc537dd8-080a-4fbd-8e29-e6a96d0e9180

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Theorems.hex_a7.hex_51.Thm_Komlos_support_tent_subset


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (N : ℕ) :
    Function.support (gridF N) ⊆ Icc (-(gridM N : ℤ)) (gridM N) := by
  intro j hj
  apply support_tent_subset
  intro h
  exact hj (by rw [gridF, h, zero_div])
end Komlos
