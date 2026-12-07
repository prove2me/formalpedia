-- Prove2me | solution 2 for QuadraticMap.IsometryEquiv.one_eq_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:28:09.837482+00:00
-- url     : https://prove2.me/submissions/8c7c18b2-0302-4cd0-b0fd-d301b074a76e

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
theorem solution (Q : QuadraticMap R M N) : (1 : Q.IsometryEquiv Q) = refl Q := by 
  first | rfl | exact le_rfl | simp
