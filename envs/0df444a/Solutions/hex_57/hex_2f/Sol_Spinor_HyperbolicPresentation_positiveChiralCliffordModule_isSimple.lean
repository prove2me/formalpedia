-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.positiveChiralCliffordModule_isSimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:31:15.138658+00:00
-- url     : https://prove2.me/submissions/a978ed23-b4cc-47c4-8b77-2b4dc959b3e9

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_71.hex_56.Thm_Spinor_HyperbolicPresentation_evenCliffordModule_isSimple

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
variable [FiniteDimensional K V]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution (P : HyperbolicPresentation Q) :
    letI := P.positiveChiralCliffordModule
    IsSimpleModule (CliffordAlgebra.even Q) P.positiveChiralSpinorModule := by
  letI := P.positiveChiralCliffordModule
  letI := P.evenCliffordModule
  haveI : IsSimpleModule (CliffordAlgebra.even Q) P.evenSpinorModule :=
    P.evenCliffordModule_isSimple
  exact IsSimpleModule.congr (P.positiveChiralCliffordLinearEquivEven)
end Spinor.HyperbolicPresentation
