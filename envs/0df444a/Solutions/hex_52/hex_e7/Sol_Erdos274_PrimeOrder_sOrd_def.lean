-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:57:42.792861+00:00
-- url     : https://prove2.me/submissions/434c0233-fe4a-417d-b946-0df71a477731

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
    sOrd p = ∑ q ∈ p.primesBelow, ((q : ℚ) ^ ordMod p q)⁻¹ := rfl
end Erdos274.PrimeOrder
