-- Prove2me | solution 2 for Erdos919.aleph2_eq_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:35.483404+00:00
-- url     : https://prove2.me/submissions/a9dc1ec2-6373-4934-9568-8138652d005e

module
public import Mathlib
public import Definitions.hex_36.hex_17.Def_Erdos919Palomar_Solution
set_option autoImplicit false
@[expose] public section
public section
universe u
open Cardinal Ordinal Set SimpleGraph
open Erdos919
noncomputable section
theorem solution : (ℵ_ 2 : Cardinal.{u}) = Order.succ ℵ₁ := by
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
  | (try unfold Cardinal; try unfold Order.succ; first | rfl | ring | abel | norm_num | simp_all | grind)
