-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.finrank_isotropicSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:35:57.679883+00:00
-- url     : https://prove2.me/submissions/bb2583ae-926b-4b33-b20b-79bf5483cd7b

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_d8.hex_79.Thm_Spinor_finrank_hyperbolicIsotropicSubmodule


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
namespace Spinor.HyperbolicPresentation
theorem _root_.solution (P : HyperbolicPresentation Q) :
    Module.finrank K (P.isotropicSubmodule) = Module.finrank K P.W :=
  finrank_hyperbolicIsotropicSubmodule (K := K) (Q := Q) (W := P.W) P.iso
end Spinor.HyperbolicPresentation
