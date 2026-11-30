-- Prove2me | solution 1 for Erdos274.PrimeOrder.ordMod_thirteen_eleven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:16:26.029493+00:00
-- url     : https://prove2.me/submissions/a26af6da-d360-41e5-ac17-a73090cd3b4c

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_de.hex_4d.Thm_Erdos274_PrimeOrder_ordMod_eq_of

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : ordMod 13 11 = 12 :=
  ordMod_eq_of (by norm_num) (by decide) (by decide)
end Erdos274.PrimeOrder
