-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.finrank_spinorModule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:35:58.436337+00:00
-- url     : https://prove2.me/submissions/f5c18ee7-dbb2-4bb9-94cf-c63bc35cb845

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_47.hex_75.Thm_Spinor_finrank_isotropicExteriorModel_of_hyperbolic


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [FiniteDimensional K V]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution (P : HyperbolicPresentation Q) :
    Module.finrank K (P.spinorModule) = 2 ^ (Module.finrank K V / 2) :=
  finrank_isotropicExteriorModel_of_hyperbolic (K := K) (Q := Q) (W := P.W) P.iso
end Spinor.HyperbolicPresentation
