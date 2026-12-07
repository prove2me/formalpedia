-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.LastBlockContinuity.continuous_unipotent_vector_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:54.820492+00:00
-- url     : https://prove2.me/submissions/48aa4369-c9f2-47b2-9546-b2df5db053e2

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
