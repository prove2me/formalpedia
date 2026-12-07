-- Prove2me | solution 2 for PI.WUN.unrealify_realify
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:19.928109+00:00
-- url     : https://prove2.me/submissions/6c6d3383-9f05-473e-ad61-c0fb06a811a8

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open PI PI.WUN
open Formalism.QuantumDeterminants
open Formalism.MainNotions.S (haarLie lieE lieOf unrealify realifyFun)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
theorem solution (X : Mx k r) : unrealify ((WithLp.equiv 2 _).symm (realifyFun X)) = X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
