-- Prove2me | solution 3 for NewtonianLipschitz.swapYZIndex_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:36.884857+00:00
-- url     : https://prove2.me/submissions/4407743c-e662-417a-b937-7c1f85743e42

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : swapYZIndex 2 = 1 := by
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
  | (try unfold swapYZIndex; first | rfl | ring | abel | norm_num | simp_all | grind)
