-- Prove2me | solution 1 for Spinor.positiveWittCliffordModule_isSimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:36:43.562894+00:00
-- url     : https://prove2.me/submissions/2d793d4b-be04-4249-92df-745aa53dcbf3

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_57.hex_2f.Thm_Spinor_HyperbolicPresentation_positiveChiralCliffordModule_isSimple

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
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    letI := positiveWittCliffordModule (K := K) Q e
    IsSimpleModule (CliffordAlgebra.even Q) (positiveWittExterior (K := K) Q) := by
  exact HyperbolicPresentation.positiveChiralCliffordModule_isSimple
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e)
end Spinor
