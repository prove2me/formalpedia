-- Prove2me | solution 1 for Spinor.finrank_oddExterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:24:11.34886+00:00
-- url     : https://prove2.me/submissions/6f21872c-164e-4423-85de-e4da2b173347

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_59.hex_e5.Thm_Spinor_finrank_evenExterior_eq_finrank_oddExterior
import Theorems.hex_80.hex_39.Thm_Spinor_finrank_evenExterior

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W : Submodule K V}
namespace Spinor
theorem _root_.solution (W : Submodule K V) (hW : 0 < Module.finrank K W) :
    Module.finrank K (oddExteriorSubmodule (K := K) W) = 2 ^ (Module.finrank K W - 1) := by
  rw [← finrank_evenExterior_eq_finrank_oddExterior (K := K) W hW]
  exact finrank_evenExterior (K := K) W hW
end Spinor
