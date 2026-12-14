-- Prove2me | solution 3 for Erdos274.PrimeOrder.lambdaBelow_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:10.272338+00:00
-- url     : https://prove2.me/submissions/48c2df17-520d-41d8-8044-9c8f25a4adf0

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
theorem solution (p : ℕ) :
    lambdaBelow p = ∏ q ∈ p.primesBelow, (q : ℚ) / (q + 1) := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
