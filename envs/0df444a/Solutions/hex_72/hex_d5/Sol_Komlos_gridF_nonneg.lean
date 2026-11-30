-- Prove2me | solution 1 for Komlos.gridF_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:18:25.778795+00:00
-- url     : https://prove2.me/submissions/de3e875b-0f31-490c-911c-da6977f2b0df

module
public import Definitions.hex_64.hex_7b.Def_Komlos_Tent
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Theorems.hex_cd.hex_ef.Thm_Komlos_tent_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
namespace Komlos
theorem _root_.solution (N : ℕ) (j : ℤ) : 0 ≤ gridF N j :=
  div_nonneg (tent_nonneg _ _) (Real.sqrt_nonneg _)
end Komlos
