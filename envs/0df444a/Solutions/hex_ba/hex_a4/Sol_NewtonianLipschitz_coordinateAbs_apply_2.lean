-- Prove2me | solution 2 for NewtonianLipschitz.coordinateAbs_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.373548+00:00
-- url     : https://prove2.me/submissions/6d8e4f2a-3e07-42ac-8477-3aa05174e002

module
public import Definitions.hex_f0.hex_b3.Def_NewtonianLipschitz_NormalizedSharpBound
public import Definitions.hex_a4.hex_4b.Def_NewtonianLipschitz_JacobianSymmetries
set_option autoImplicit true
@[expose] public section
public section
open NewtonianLipschitz
theorem solution (x : Vec3) (i : Fin 3) :
    coordinateAbs x i = |x i| := by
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
  | (try unfold coordinateAbs; first | rfl | simp_all | ring | omega | grind | aesop)
