-- Prove2me | solution 2 for OpenQuantumProblem35.permuteState_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:36:37.054489+00:00
-- url     : https://prove2.me/submissions/67b4d30b-3059-45c6-b389-79334be7778a

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
theorem solution {n d : ℕ} (ψ : StateVector n d) :
    permuteState (Equiv.refl (Fin n)) ψ = ψ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
