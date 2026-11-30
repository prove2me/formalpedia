-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrdSq_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:14:17.796328+00:00
-- url     : https://prove2.me/submissions/82a10a87-b6ed-41d0-8b50-ca9d3405c685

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
theorem _root_.solution (p : ℕ) :
    sOrdSq p = ∑ q ∈ p.primesBelow, ((q : ℚ) ^ (2 * ordMod p q))⁻¹ := rfl
end Erdos274.PrimeOrder
