-- Prove2me | solution 3 for Erdos274.PrimeOrder.rangeBound_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.627732+00:00
-- url     : https://prove2.me/submissions/2e27226a-b6dd-458d-bb4e-31d9cf1c9b2e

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
set_option maxHeartbeats 120000
theorem solution (a b : ℕ) :
    rangeBound a b = ∑ q ∈ b.primesBelow, min (((q : ℚ) ^ 2)⁻¹) (((a : ℚ) + 1)⁻¹) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
