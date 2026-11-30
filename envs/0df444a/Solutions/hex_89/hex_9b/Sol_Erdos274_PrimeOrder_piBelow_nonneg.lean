-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:34.015481+00:00
-- url     : https://prove2.me/submissions/d026cb49-7090-4a1a-9026-00f06f3a2a17

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_18.hex_a3.Thm_Erdos274_mertensProd_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution (p : ℕ) : 0 ≤ piBelow p :=
  mertensProd_nonneg fun _ hq ↦ Nat.prime_of_mem_primesBelow hq
end Erdos274.PrimeOrder
