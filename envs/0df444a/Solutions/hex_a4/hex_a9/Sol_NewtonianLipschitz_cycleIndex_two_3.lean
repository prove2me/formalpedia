-- Prove2me | solution 3 for NewtonianLipschitz.cycleIndex_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:36.537426+00:00
-- url     : https://prove2.me/submissions/46f8ce74-703b-49d9-80da-3ce93179f20c

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : cycleIndex 2 = 0 := by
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
  | (try unfold cycleIndex; first | rfl | ring | abel | norm_num | simp_all | grind)
