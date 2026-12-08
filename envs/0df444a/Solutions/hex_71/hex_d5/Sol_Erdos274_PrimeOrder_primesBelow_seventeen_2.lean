-- Prove2me | solution 2 for Erdos274.PrimeOrder.primesBelow_seventeen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:25.236507+00:00
-- url     : https://prove2.me/submissions/2388e967-2a8d-4793-b295-fdd0b3447446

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
theorem solution : Nat.primesBelow 17 = {2, 3, 5, 7, 11, 13} := by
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
