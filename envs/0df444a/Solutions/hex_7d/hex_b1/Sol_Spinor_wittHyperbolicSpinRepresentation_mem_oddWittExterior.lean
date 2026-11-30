-- Prove2me | solution 1 for Spinor.wittHyperbolicSpinRepresentation_mem_oddWittExterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:57.714884+00:00
-- url     : https://prove2.me/submissions/ba8d121c-0e5f-459c-9388-ce70ea8ad4ab

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    {g : spinGroup Q}
    {x : WittExteriorModel (K := K) Q} (hx : x ∈ oddWittExterior (K := K) Q) :
    wittHyperbolicSpinRepresentation (K := K) Q e g x ∈ oddWittExterior (K := K) Q := by
  exact hyperbolicSpinRepresentation_mem_oddExteriorSubmodule (K := K) (W := Q.wittSubspace) e hx
end Spinor
