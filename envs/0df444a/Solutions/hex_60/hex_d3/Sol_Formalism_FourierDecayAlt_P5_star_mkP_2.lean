-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P5.star_mkP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:22:20.978842+00:00
-- url     : https://prove2.me/submissions/6b222a66-ea09-4b6d-bc22-475c5cad06c5

import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate ContDiff
open Filter Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (A B : Module.End ℂ V) : star (mkP A B : Pr V) = mkP B A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
