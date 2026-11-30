-- Prove2me | solution 1 for Spinor.finrank_eq_twice_finrank_of_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:23:16.772877+00:00
-- url     : https://prove2.me/submissions/893ef127-1697-4cd5-8fe2-cf4bd9d296de

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K W)) :
    Module.finrank K V = 2 * Module.finrank K W := by
  calc
    Module.finrank K V = Module.finrank K (Module.Dual K W × W) :=
      LinearEquiv.finrank_eq e.toLinearEquiv
    _ = Module.finrank K (Module.Dual K W) + Module.finrank K W := Module.finrank_prod
    _ = 2 * Module.finrank K W := by rw [Subspace.dual_finrank_eq]; ring
end Spinor
