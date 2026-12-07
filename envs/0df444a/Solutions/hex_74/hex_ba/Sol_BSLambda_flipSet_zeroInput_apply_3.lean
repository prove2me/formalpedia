-- Prove2me | solution 3 for BSLambda.flipSet_zeroInput_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:29.18412+00:00
-- url     : https://prove2.me/submissions/9053993c-7c87-4b1e-9512-261c74339e13

module
public import Mathlib.InformationTheory.Hamming
public import Definitions.hex_82.hex_8b.Def_LeanPool_BlockSpectralSensitivity_Defs_Cube
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
variable {V : Type*}
variable [DecidableEq V]
theorem solution (A : Finset V) (v : V) :
    flipSet (zeroInput V) A v = decide (v ∈ A) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
