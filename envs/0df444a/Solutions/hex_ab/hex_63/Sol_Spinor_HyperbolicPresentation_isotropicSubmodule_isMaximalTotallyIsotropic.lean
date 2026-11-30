-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.isotropicSubmodule_isMaximalTotallyIsotropic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:35:58.962147+00:00
-- url     : https://prove2.me/submissions/72ef56c2-fe38-49e9-aa79-70db9b11da42

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_1e.hex_18.Thm_Spinor_hyperbolicIsotropicSubmodule_isMaximalTotallyIsotropic


set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) : Q.IsMaximalTotallyIsotropic (P.isotropicSubmodule) :=
  hyperbolicIsotropicSubmodule_isMaximalTotallyIsotropic
    (K := K) (Q := Q) (W := P.W) P.iso
end Spinor.HyperbolicPresentation
