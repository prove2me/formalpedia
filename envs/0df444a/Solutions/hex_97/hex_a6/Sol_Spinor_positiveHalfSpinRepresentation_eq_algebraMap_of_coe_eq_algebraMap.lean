-- Prove2me | solution 1 for Spinor.positiveHalfSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:34:29.078138+00:00
-- url     : https://prove2.me/submissions/f97ddf5f-9653-415a-adbc-27a7c98f25a1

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
theorem _root_.solution
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) :
    positiveHalfSpinRepresentation (K := K) Q hQ hsplit x =
      algebraMap K (Module.End K (positiveHalfSpinorModule (K := K) Q)) r := by
  exact HyperbolicPresentation.positiveChiralSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit) x r hx
end Spinor
