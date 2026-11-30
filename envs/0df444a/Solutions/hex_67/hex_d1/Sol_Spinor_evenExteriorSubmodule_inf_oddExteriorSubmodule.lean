-- Prove2me | solution 1 for Spinor.evenExteriorSubmodule_inf_oddExteriorSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:32.900032+00:00
-- url     : https://prove2.me/submissions/b0b74ad4-031b-43f1-ab62-780ee8647071

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel

set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
namespace Spinor
theorem _root_.solution (W : Submodule K V) :
    evenExteriorSubmodule (K := K) W ⊓ oddExteriorSubmodule (K := K) W = ⊥ :=
  (evenExteriorSubmodule_isCompl (K := K) (W := W)).inf_eq_bot
end Spinor
