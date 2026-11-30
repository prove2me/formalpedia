-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.not_nonempty_evenOddCliffordLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:30:44.705133+00:00
-- url     : https://prove2.me/submissions/ecb3a65d-f944-477e-94a7-e456edefe043

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_ee.hex_2a.Thm_Spinor_not_nonempty_evenOddHyperbolicCliffordLinearEquiv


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
    (P : HyperbolicPresentation Q) :
    letI := P.evenCliffordModule
    letI := P.oddCliffordModule
    ¬ Nonempty (P.evenSpinorModule ≃ₗ[CliffordAlgebra.even Q] P.oddSpinorModule) := by
  exact not_nonempty_evenOddHyperbolicCliffordLinearEquiv
    (K := K) (Q := Q) (W := P.W) P.iso
end Spinor.HyperbolicPresentation
