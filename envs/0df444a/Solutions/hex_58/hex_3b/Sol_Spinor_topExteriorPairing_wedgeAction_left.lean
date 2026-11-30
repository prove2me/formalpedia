-- Prove2me | solution 1 for Spinor.topExteriorPairing_wedgeAction_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:03.72079+00:00
-- url     : https://prove2.me/submissions/e02eeb04-1690-4617-a6db-b31c204b36cd

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
namespace Spinor
theorem _root_.solution (W : Submodule K V)
    [FiniteDimensional K W] (w : W) (x y : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
        (wedgeAction (K := K) W w x) y =
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
        (wedgeAction (K := K) W w y) := by
  simp [ExteriorAlgebra.topExteriorPairing, wedgeAction_apply, mul_assoc]
end Spinor
