-- Prove2me | solution 2 for NewtonianLipschitz.toPhysicalVec3_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.388392+00:00
-- url     : https://prove2.me/submissions/3402e501-e54e-4213-bfee-78e6ddc5a955

module
public import Mathlib
public import Definitions.hex_8a.hex_be.Def_NewtonianLipschitz_Basic
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (q : Vec3) (i : Fin 3) :
    toPhysicalVec3 q i = q i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toPhysicalVec3; first | rfl | simp_all | ring | omega | grind | aesop)
