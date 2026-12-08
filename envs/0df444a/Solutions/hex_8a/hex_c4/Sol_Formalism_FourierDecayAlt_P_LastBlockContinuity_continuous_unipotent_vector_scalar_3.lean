-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.LastBlockContinuity.continuous_unipotent_vector_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:29:02.206183+00:00
-- url     : https://prove2.me/submissions/7a33f300-1d9c-4ca8-9865-a0b0bcbeaf89

import Definitions.hex_51.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PosCoreQ
import Definitions.hex_09.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousUnipotentVectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.JCTx6 Formalism.FourierDecayAlt.P.JCTx6.Pos Formalism.FourierDecayAlt.P.PBE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution (n : ℕ) (v : G.UT (n + 1) → ℂ) : Continuous (fun t : ℂ => Zv n t v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
