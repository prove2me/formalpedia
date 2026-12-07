-- Prove2me | solution 2 for OpenQuantumProblem35.diagonalState_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:05:08.840486+00:00
-- url     : https://prove2.me/submissions/7da6edaa-4dcb-465a-8274-79cf0c4061ed

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
theorem solution {n d : ℕ} (x : Config n d) :
    diagonalState n d x = if IsConstantConfig x then uniformCoeff d else 0 := by 
  rfl
