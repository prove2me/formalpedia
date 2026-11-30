-- Prove2me | solution 1 for Erdos274.PrimeOrder.rangeBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:37.801329+00:00
-- url     : https://prove2.me/submissions/8e11c6b9-5352-43bb-bbb7-4a0888f8aaea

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
theorem _root_.solution (a b : ℕ) : 0 ≤ rangeBound a b :=
  Finset.sum_nonneg fun q _ ↦ le_min (by positivity) (by positivity)
end Erdos274.PrimeOrder
