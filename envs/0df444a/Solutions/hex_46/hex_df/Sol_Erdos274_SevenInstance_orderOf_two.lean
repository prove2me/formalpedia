-- Prove2me | solution 1 for Erdos274.SevenInstance.orderOf_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:28.247079+00:00
-- url     : https://prove2.me/submissions/e09ff324-0f88-4593-95e4-5c070f24610b

module
public import Definitions.hex_5a.hex_52.Def_Erdos274_KnownCases_Solvable_SevenClosure
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_93.hex_97.Def_Erdos274_KnownCases_Solvable_SevenInstance
public import Theorems.hex_68.hex_e9.Thm_Erdos274_PrimeOrder_ordMod_seven_two


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenInstance
open Set ExpWeight ApexCharging SevenClosure DivisorWeight
open scoped ENNReal NNReal
namespace Erdos274.SevenInstance
theorem _root_.solution : orderOf (2 : ZMod 7) = 3 :=
  PrimeOrder.ordMod_seven_two
end Erdos274.SevenInstance
