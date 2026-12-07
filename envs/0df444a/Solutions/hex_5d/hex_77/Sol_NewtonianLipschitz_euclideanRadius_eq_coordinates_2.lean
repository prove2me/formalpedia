-- Prove2me | solution 2 for NewtonianLipschitz.euclideanRadius_eq_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:37:17.423473+00:00
-- url     : https://prove2.me/submissions/07a6700c-a3e3-4848-84ac-483320a97f90

module
public import Mathlib
public import Definitions.hex_8a.hex_be.Def_NewtonianLipschitz_Basic
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (x : Vec3) :
    euclideanRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
