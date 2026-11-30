-- Prove2me | solution 1 for Spinor.splitWittSpinRepresentation_mem_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:17.763071+00:00
-- url     : https://prove2.me/submissions/59bd6dfe-ec0f-49b2-9e56-8be0e3bf4f45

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
    {g : spinGroup Q} {x : WittExteriorModel (K := K) Q}
    (hx : x ∈ evenWittExterior (K := K) Q) :
    splitWittSpinRepresentation (K := K) Q hQ hsplit g x ∈ evenWittExterior (K := K) Q := by
  exact HyperbolicPresentation.spinRepresentation_mem_even
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit) hx
end Spinor
