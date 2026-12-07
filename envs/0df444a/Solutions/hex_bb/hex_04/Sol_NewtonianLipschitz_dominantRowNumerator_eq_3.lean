-- Prove2me | solution 3 for NewtonianLipschitz.dominantRowNumerator_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:35:46.09846+00:00
-- url     : https://prove2.me/submissions/8e2cf3bf-8484-440b-a0cd-374deb75a2c4

module
public import Mathlib
public import Definitions.hex_bc.hex_a1.Def_NewtonianLipschitz_JacobianRows
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (u v : ℝ) :
    dominantRowNumerator u v = 2 - u ^ 2 - v ^ 2 + 3 * (u + v) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
