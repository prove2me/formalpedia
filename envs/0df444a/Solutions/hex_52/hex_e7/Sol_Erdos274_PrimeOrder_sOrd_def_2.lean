-- Prove2me | solution 2 for Erdos274.PrimeOrder.sOrd_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:22.921214+00:00
-- url     : https://prove2.me/submissions/331c4057-d131-406f-98c8-f2d645d7b49d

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
    sOrd p = ∑ q ∈ p.primesBelow, ((q : ℚ) ^ ordMod p q)⁻¹ := by 
  rfl
