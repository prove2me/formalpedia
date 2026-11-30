-- Prove2me | solution 1 for Spinor.negativeWittCliffordModule_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:29:09.609485+00:00
-- url     : https://prove2.me/submissions/071d06cd-2699-4fc6-b1c5-810a86c18533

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
    (a : CliffordAlgebra.even Q) (x : negativeWittExterior (K := K) Q) :
    letI := negativeWittCliffordModule (K := K) Q e
    a • x = negativeWittCliffordAction (K := K) Q e a x := by
  exact HyperbolicPresentation.negativeChiralCliffordModule_smul
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e) (a := a) (x := x)
end Spinor
