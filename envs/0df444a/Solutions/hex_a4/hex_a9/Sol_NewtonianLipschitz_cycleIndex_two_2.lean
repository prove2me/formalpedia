-- Prove2me | solution 2 for NewtonianLipschitz.cycleIndex_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:57.671712+00:00
-- url     : https://prove2.me/submissions/3e736e04-ed4f-48c7-b46d-735d4d5fa058

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : cycleIndex 2 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
