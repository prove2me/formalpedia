-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P5.mem_matSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:06.620941+00:00
-- url     : https://prove2.me/submissions/902c6bcd-5d64-485b-bda5-0e4f4393890d

import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_45.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMemMatrixAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
variable {A : Type} [Ring A] [Algebra ℂ A]
theorem solution {C : Subalgebra ℂ A} {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n A} :
    M ∈ matSub C n ↔ ∀ i j, M i j ∈ C := by 
  exact Iff.rfl
