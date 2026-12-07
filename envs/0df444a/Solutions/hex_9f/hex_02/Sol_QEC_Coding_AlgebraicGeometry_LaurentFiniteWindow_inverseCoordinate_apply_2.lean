-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.LaurentFiniteWindow.inverseCoordinate_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:28.363305+00:00
-- url     : https://prove2.me/submissions/6e59d04f-3ca6-4868-a724-c58ffd22dbcf

import Mathlib
import Definitions.hex_54.hex_c7.Def_QEC_Coding_AlgebraicGeometry_RiemannRoch_LaurentFiniteWindow
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.LaurentFiniteWindow
open scoped Polynomial Pointwise
variable (k : Type*) [Field k]
theorem solution (p : k[X]) :
    inverseCoordinate k p = LaurentPolynomial.invert p.toLaurent := by 
  rfl
