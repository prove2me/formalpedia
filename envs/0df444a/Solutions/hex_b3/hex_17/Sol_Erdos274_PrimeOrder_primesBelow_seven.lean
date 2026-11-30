-- Prove2me | solution 1 for Erdos274.PrimeOrder.primesBelow_seven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:19:42.159768+00:00
-- url     : https://prove2.me/submissions/84a17719-a038-4df6-8cdb-3cbb15354562

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : Nat.primesBelow 7 = {2, 3, 5} := by decide
end Erdos274.PrimeOrder
