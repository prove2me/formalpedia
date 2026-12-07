-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.JFxDs5.castW_ct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:32.446483+00:00
-- url     : https://prove2.me/submissions/dd92dd39-2264-48e2-9c95-8ccda39e1f40

import Definitions.hex_da.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDomainMeasurable
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_20.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LastLevelSliceOfScalar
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JFxDs5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k : ℕ}
theorem solution (a : B.Mat k 0) : (castW a)ᴴ = castW aᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
