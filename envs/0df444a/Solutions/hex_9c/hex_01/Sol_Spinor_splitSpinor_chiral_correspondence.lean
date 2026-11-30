-- Prove2me | solution 1 for Spinor.splitSpinor_chiral_correspondence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:38:47.031083+00:00
-- url     : https://prove2.me/submissions/58489114-19c8-4b03-9925-6e5e2e6253cc

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_b4.hex_fd.Thm_Spinor_positiveHalfSpinorModule_eq_ambient_positiveChiral
import Theorems.hex_e1.hex_3f.Thm_Spinor_negativeHalfSpinorModule_eq_ambient_negativeChiral

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) :
    positiveHalfSpinorModule (K := K) Q =
        positiveChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace) ∧
      negativeHalfSpinorModule (K := K) Q =
        negativeChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace) ∧
      positiveHalfSpinorModule (K := K) Q = evenWittExterior (K := K) Q ∧
      negativeHalfSpinorModule (K := K) Q = oddWittExterior (K := K) Q :=
  ⟨positiveHalfSpinorModule_eq_ambient_positiveChiral (K := K) Q,
    negativeHalfSpinorModule_eq_ambient_negativeChiral (K := K) Q,
    positiveHalfSpinorModule_eq_evenWittExterior (K := K) Q,
    negativeHalfSpinorModule_eq_oddWittExterior (K := K) Q⟩
end Spinor
