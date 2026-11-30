-- Prove2me | solution 1 for Spinor.finrank_wittExteriorModel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:53.324866+00:00
-- url     : https://prove2.me/submissions/b4eab821-cc6a-4918-b9fe-8f2f545c2a93

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_b2.hex_f5.Thm_Spinor_finrank_isotropicExteriorModel

set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) :
    Module.finrank K (WittExteriorModel (K := K) Q) = 2 ^ Q.wittIndex := by
  rw [finrank_isotropicExteriorModel, Q.finrank_wittSubspace]
end Spinor
