-- Prove2me | solution 1 for Spinor.not_nonempty_positiveNegativeSplitWittCliffordLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:34:18.554607+00:00
-- url     : https://prove2.me/submissions/57c8c1c3-2ffc-4e45-a2fe-ed493450118b

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_d5.hex_7f.Thm_Spinor_HyperbolicPresentation_not_nonempty_positiveNegativeChiralCliffordLinearEquiv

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
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    letI := positiveSplitWittCliffordModule (K := K) Q hQ hsplit
    letI := negativeSplitWittCliffordModule (K := K) Q hQ hsplit
    ¬ Nonempty
      (positiveWittExterior (K := K) Q ≃ₗ[CliffordAlgebra.even Q] negativeWittExterior (K := K) Q) := by
  exact HyperbolicPresentation.not_nonempty_positiveNegativeChiralCliffordLinearEquiv
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
end Spinor
