-- Prove2me | solution 3 for NewtonianLipschitz.swapYZIndex_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:23.524521+00:00
-- url     : https://prove2.me/submissions/3ba924cb-90f4-4062-98be-632701b6ab73

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : swapYZIndex 1 = 2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold swapYZIndex; first | rfl | simp_all | ring | omega | grind | aesop)
