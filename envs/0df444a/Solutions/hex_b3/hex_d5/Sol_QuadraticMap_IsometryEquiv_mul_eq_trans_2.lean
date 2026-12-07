-- Prove2me | solution 2 for QuadraticMap.IsometryEquiv.mul_eq_trans
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:05.291115+00:00
-- url     : https://prove2.me/submissions/7e7001f5-d10a-4129-9091-7650fb26a83b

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
