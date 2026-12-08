-- Prove2me | solution 2 for Erdos274.PrimeOrder.primesBelow_seven
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:21.142355+00:00
-- url     : https://prove2.me/submissions/01c77416-ce4c-4569-a398-64d9e5bff80b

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
theorem solution : Nat.primesBelow 7 = {2, 3, 5} := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Nat.primesBelow; first | rfl | ring | abel | norm_num | simp_all | grind)
