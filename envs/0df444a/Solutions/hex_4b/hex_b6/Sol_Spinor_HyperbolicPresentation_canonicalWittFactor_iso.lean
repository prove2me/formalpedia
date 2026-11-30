-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.canonicalWittFactor_iso
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:36:28.29834+00:00
-- url     : https://prove2.me/submissions/3207a39f-ad96-44b7-bce4-77f0e9133430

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
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}
namespace Spinor.HyperbolicPresentation
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (canonicalWittFactor (K := K) Q hQ).iso =
      let eW := QuadraticForm.orthogonalAmbientWittSubspaceEquivOfIsCompl
        (K := K) Q Q.wittSubspace Q.wittSubspaceComplement
      (QuadraticForm.orthogonalAmbientWittResidualSplitIsometryEquivOfIsCompl
        (K := K) (Q := Q) (W := Q.wittSubspace) (U := Q.wittSubspaceComplement)
        hQ Q.wittSubspace_isTotallyIsotropic Q.wittSubspaceComplement_isCompl).trans
        (QuadraticForm.dualProdIsometry (R := K) eW.symm) := rfl
end Spinor.HyperbolicPresentation
