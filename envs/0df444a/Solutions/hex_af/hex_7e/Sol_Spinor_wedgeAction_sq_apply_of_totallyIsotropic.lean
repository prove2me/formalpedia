-- Prove2me | solution 1 for Spinor.wedgeAction_sq_apply_of_totallyIsotropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:17.62559+00:00
-- url     : https://prove2.me/submissions/80f0d0a8-0aa6-4ead-b59e-3ec251e1aa80

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_10.hex_1b.Thm_Spinor_wedgeAction_sq_apply
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
namespace Spinor
theorem _root_.solution {Q : QuadraticForm K V} {W : Submodule K V}
    (hW : Q.IsTotallyIsotropic W) (w : W) (x : IsotropicExteriorModel (K := K) W) :
    wedgeAction (K := K) W w (wedgeAction (K := K) W w x) = Q w • x := by
  rw [wedgeAction_sq_apply]
  simp [hW w]
end Spinor
