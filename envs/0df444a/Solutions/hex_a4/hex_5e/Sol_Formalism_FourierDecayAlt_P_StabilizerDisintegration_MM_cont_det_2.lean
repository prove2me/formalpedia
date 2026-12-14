-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM.cont_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:27:22.744519+00:00
-- url     : https://prove2.me/submissions/b7d1d735-4146-4da1-b2ac-1d4ec42729b2

import Mathlib
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_a7.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMOfCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {X : Type*} [MeasurableSpace X] {n : ℕ}
theorem solution : Continuous fun M : Fin n → Fin n → ℂ => (Matrix.of M).det := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Matrix.of; try unfold det; first | fun_prop | continuity | measurability | simp_all | aesop)
