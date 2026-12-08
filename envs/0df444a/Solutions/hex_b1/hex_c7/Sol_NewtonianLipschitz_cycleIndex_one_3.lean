-- Prove2me | solution 3 for NewtonianLipschitz.cycleIndex_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:23.391514+00:00
-- url     : https://prove2.me/submissions/5d0648a2-b189-4699-be74-5655ba241494

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : cycleIndex 1 = 2 := by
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
  | (try unfold cycleIndex; first | rfl | simp_all | ring | omega | grind | aesop)
