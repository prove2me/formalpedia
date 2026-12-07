-- Prove2me | solution 2 for NewtonianLipschitz.swapYZIndex_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:59.230474+00:00
-- url     : https://prove2.me/submissions/c05c1de4-99e6-4e3c-9ba8-ff67639c009a

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : swapYZIndex 2 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
