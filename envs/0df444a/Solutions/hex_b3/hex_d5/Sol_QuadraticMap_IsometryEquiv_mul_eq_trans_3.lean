-- Prove2me | solution 3 for QuadraticMap.IsometryEquiv.mul_eq_trans
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:39:09.147838+00:00
-- url     : https://prove2.me/submissions/66ecfb57-4868-4855-bc45-41b8579873b4

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
set_option autoImplicit false
open QuadraticMap
open QuadraticMap.IsometryEquiv
variable {R M N : Type*}
variable [CommSemiring R]
variable [AddCommMonoid M] [AddCommMonoid N]
variable [Module R M] [Module R N]
theorem solution {Q : QuadraticMap R M N} (f g : Q.IsometryEquiv Q) : f * g = g.trans f := by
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
  | (try unfold g.trans; first | rfl | ring | abel | norm_num | simp_all | grind)
