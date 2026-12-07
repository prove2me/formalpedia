-- Prove2me | solution 2 for NewtonianLipschitz.cycleIndex_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:29:29.655833+00:00
-- url     : https://prove2.me/submissions/f1e8e13c-c9a1-483a-94bd-211d05a77b38

module
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
public import Definitions.hex_d9.hex_b9.Def_NewtonianLipschitz_JacobianPermutations
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution : cycleIndex 1 = 2 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
