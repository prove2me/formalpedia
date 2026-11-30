-- Prove2me | solution 1 for P2M_Spinor_wittCliffordAction_apply___ee1bcc6ac502
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:29:10.746165+00:00
-- url     : https://prove2.me/submissions/97a521ef-dde1-4885-9bfa-fa34c0485c93

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (v : V) (x : WittExteriorModel (K := K) Q) :
    wittCliffordAction (K := K) Q e (CliffordAlgebra.ι Q v) x =
      splitGeneratorAction (K := K) Q.wittSubspace (e v) x := by
  exact HyperbolicPresentation.cliffordAction_apply_ι
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e) v x
end Spinor
