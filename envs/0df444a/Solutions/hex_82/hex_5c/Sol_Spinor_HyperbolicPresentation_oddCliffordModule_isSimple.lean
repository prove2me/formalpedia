-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.oddCliffordModule_isSimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:30:41.327365+00:00
-- url     : https://prove2.me/submissions/470882f0-7584-4498-9501-c9cb89d56d63

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_35.hex_70.Thm_Spinor_oddHyperbolicCliffordAction_isSimpleModule


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution [FiniteDimensional K V] (P : HyperbolicPresentation Q)
    (hW : 0 < Module.finrank K P.W) :
    letI := P.oddCliffordModule
    IsSimpleModule (CliffordAlgebra.even Q) P.oddSpinorModule := by
  exact oddHyperbolicCliffordAction_isSimpleModule
    (K := K) (Q := Q) (W := P.W) P.iso hW
end Spinor.HyperbolicPresentation
