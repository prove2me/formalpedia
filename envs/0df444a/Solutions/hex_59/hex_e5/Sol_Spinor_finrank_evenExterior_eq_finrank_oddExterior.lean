-- Prove2me | solution 1 for Spinor.finrank_evenExterior_eq_finrank_oddExterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:23:09.121006+00:00
-- url     : https://prove2.me/submissions/c32fd0ba-2331-41b7-b616-aaa128cb4469

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W : Submodule K V}
namespace Spinor
theorem _root_.solution (W : Submodule K V)
    (hW : 0 < Module.finrank K W) :
    Module.finrank K (evenExteriorSubmodule (K := K) W) =
      Module.finrank K (oddExteriorSubmodule (K := K) W) := by
  exact LinearEquiv.finrank_eq (evenOddSwapEquiv (K := K) W hW)
end Spinor
