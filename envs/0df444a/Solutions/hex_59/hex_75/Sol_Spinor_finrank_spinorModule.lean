-- Prove2me | solution 1 for Spinor.finrank_spinorModule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:11.998304+00:00
-- url     : https://prove2.me/submissions/ac3cfabe-88f7-41fd-a74f-ceb827504ed1

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_f4.hex_1a.Thm_ExteriorAlgebra_finrank_eq_two_pow
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) :
    Module.finrank K (SpinorModule (R := K) (M := V) Q) = 2 ^ Module.finrank K V := by
  simpa [SpinorModule] using (ExteriorAlgebra.finrank_eq_two_pow (K := K) (M := V))
end Spinor
