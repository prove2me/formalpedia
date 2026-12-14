-- Prove2me | solution 2 for Erdos919.mk_W
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:16:06.326034+00:00
-- url     : https://prove2.me/submissions/aa0c3ecc-39bf-4f6e-9d83-67cb421a29e1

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
theorem solution : #W.{u} = ℵ_ 2 := by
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
