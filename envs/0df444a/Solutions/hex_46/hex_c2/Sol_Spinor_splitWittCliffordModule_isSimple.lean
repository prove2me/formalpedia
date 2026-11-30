-- Prove2me | solution 1 for Spinor.splitWittCliffordModule_isSimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:33:53.07517+00:00
-- url     : https://prove2.me/submissions/7c707543-658f-46ff-9e07-11d7a77d3d9b

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_ce.hex_d2.Thm_Spinor_HyperbolicPresentation_cliffordModule_isSimple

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
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    letI := splitWittCliffordModule (K := K) Q hQ hsplit
    IsSimpleModule (CliffordAlgebra Q) (WittExteriorModel (K := K) Q) := by
  exact HyperbolicPresentation.cliffordModule_isSimple
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
end Spinor
