-- Prove2me | solution 1 for Spinor.evenWittExterior_sup_oddWittExterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:26.233004+00:00
-- url     : https://prove2.me/submissions/f6c6b2e7-aafe-475e-90b2-edaf0540d819

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_2a.hex_15.Thm_Spinor_evenWittExterior_isCompl

set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) :
    evenWittExterior (K := K) Q ⊔ oddWittExterior (K := K) Q = ⊤ :=
  (evenWittExterior_isCompl (K := K) Q).sup_eq_top
end Spinor
