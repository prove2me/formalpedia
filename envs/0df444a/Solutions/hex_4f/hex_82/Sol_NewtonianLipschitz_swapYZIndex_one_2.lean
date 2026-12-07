-- Prove2me | solution 2 for NewtonianLipschitz.swapYZIndex_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:29:30.59648+00:00
-- url     : https://prove2.me/submissions/52c5deda-2adb-4e51-85c7-1e2c37c3f6f1

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : swapYZIndex 1 = 2 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
