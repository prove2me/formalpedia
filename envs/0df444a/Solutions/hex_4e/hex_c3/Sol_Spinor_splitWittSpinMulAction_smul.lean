-- Prove2me | solution 1 for Spinor.splitWittSpinMulAction_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:29:56.382149+00:00
-- url     : https://prove2.me/submissions/4694c171-7087-4c4d-98c8-7e3f05d975b5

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
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (g : spinGroup Q) (x : WittExteriorModel (K := K) Q) :
    letI := splitWittSpinMulAction (K := K) Q hQ hsplit
    g • x = splitWittSpinRepresentation (K := K) Q hQ hsplit g x := rfl
end Spinor
