-- Prove2me | solution 1 for Spinor.negativeHalfSpinorSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:48.698518+00:00
-- url     : https://prove2.me/submissions/4cd58257-c911-4064-9a36-2dc1bf6df7f8

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map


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
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) {x y : spinGroup Q}
    (hxy : spinIsometryRepresentation (Q := Q) x = spinIsometryRepresentation (Q := Q) y)
    (L : Submodule K (negativeHalfSpinorModule (K := K) Q)) :
    L.map (negativeHalfSpinRepresentation (K := K) Q hQ hsplit x) =
      L.map (negativeHalfSpinRepresentation (K := K) Q hQ hsplit y) := by
  exact HyperbolicPresentation.negativeChiralSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
    hxy L
end Spinor
