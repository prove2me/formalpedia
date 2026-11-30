-- Prove2me | solution 1 for Erdos274.SevenInstance.orderOf_five
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:04.273948+00:00
-- url     : https://prove2.me/submissions/128d7e46-4920-4de8-89b5-5db4f9a46179

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Theorems.hex_8d.hex_38.Thm_Erdos274_PrimeOrder_ordMod_seven_five


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal
namespace Erdos274.SevenInstance
theorem _root_.solution : orderOf (5 : ZMod 7) = 6 :=
  PrimeOrder.ordMod_seven_five
end Erdos274.SevenInstance
