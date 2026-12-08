-- Prove2me | solution 3 for DenseTriangleFree.grotzschWt_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:48.342304+00:00
-- url     : https://prove2.me/submissions/214411a8-c058-4d18-bc95-f8ae872986bd

module
public import Mathlib
public import Definitions.hex_5a.hex_bc.Def_JinLib_Grotzsch
set_option autoImplicit true
@[expose] public section
public section
open DenseTriangleFree
theorem solution : ∑ i, grotzschWt i = 29 := by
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
  | (try unfold grotzschWt; first | rfl | ring | abel | norm_num | simp_all | grind)
