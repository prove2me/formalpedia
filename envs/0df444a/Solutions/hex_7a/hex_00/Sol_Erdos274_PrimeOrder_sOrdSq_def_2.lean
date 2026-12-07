-- Prove2me | solution 2 for Erdos274.PrimeOrder.sOrdSq_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:42.183834+00:00
-- url     : https://prove2.me/submissions/762c69c7-d761-437e-8fe1-02d93300ceac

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
theorem solution (p : ℕ) :
    sOrdSq p = ∑ q ∈ p.primesBelow, ((q : ℚ) ^ (2 * ordMod p q))⁻¹ := by 
  rfl
