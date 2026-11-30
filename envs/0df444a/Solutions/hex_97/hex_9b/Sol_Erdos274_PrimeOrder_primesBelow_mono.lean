-- Prove2me | solution 1 for Erdos274.PrimeOrder.primesBelow_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:19:23.57506+00:00
-- url     : https://prove2.me/submissions/c73215e5-1aa8-4c14-a19e-23061e94188b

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
theorem _root_.solution {m n : ℕ} (h : m ≤ n) : m.primesBelow ⊆ n.primesBelow := by
  exact Nat.primesBelow_mono h
end Erdos274.PrimeOrder
