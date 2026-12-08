-- Prove2me | solution 3 for NewtonianLipschitz.euclideanRadius_eq_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:04:13.753595+00:00
-- url     : https://prove2.me/submissions/67f7523f-e5bf-4092-acf2-f5253e23d64f

module
public import Mathlib
public import Definitions.hex_8a.hex_be.Def_NewtonianLipschitz_Basic
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (x : Vec3) :
    euclideanRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold euclideanRadius; try unfold Real.sqrt; first | rfl | ring | abel | norm_num | simp_all | grind)
