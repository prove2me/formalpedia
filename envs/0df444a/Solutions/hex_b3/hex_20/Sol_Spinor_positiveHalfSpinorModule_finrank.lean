-- Prove2me | solution 1 for Spinor.positiveHalfSpinorModule_finrank
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:38:29.091052+00:00
-- url     : https://prove2.me/submissions/13ac5b33-d23b-4200-97f7-83b0329deb79

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_c2.hex_f2.Thm_Spinor_finrank_evenWittExterior_of_hyperbolic


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) (hW : 0 < Q.wittIndex) :
    Module.finrank K (positiveHalfSpinorModule (K := K) Q) =
      2 ^ (Module.finrank K V / 2 - 1) := by
  rw [show (positiveHalfSpinorModule (K := K) Q) = evenWittExterior (K := K) Q from
    positiveWittExterior_eq_evenWittExterior Q]
  exact finrank_evenWittExterior_of_hyperbolic (K := K) Q hW
    (QuadraticForm.splitWittIsometryEquiv (K := K) Q hQ hsplit)
end Spinor
