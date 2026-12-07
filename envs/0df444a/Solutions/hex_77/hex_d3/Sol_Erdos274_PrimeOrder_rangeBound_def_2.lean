-- Prove2me | solution 2 for Erdos274.PrimeOrder.rangeBound_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:54:10.153814+00:00
-- url     : https://prove2.me/submissions/e04cd369-9b76-4853-94d2-8c90ef85b391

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
theorem solution (a b : ℕ) :
    rangeBound a b = ∑ q ∈ b.primesBelow, min (((q : ℚ) ^ 2)⁻¹) (((a : ℚ) + 1)⁻¹) := by 
  rfl
