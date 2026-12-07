-- Prove2me | solution 2 for Formalism.H.gauss_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:56.660466+00:00
-- url     : https://prove2.me/submissions/a59b6de3-4b31-41de-b8d3-d9ead1891c7c

import Definitions.hex_7a.hex_5c.Def_Formalism_LatticeTheta_LatticeSummableDecay
import Definitions.hex_ef.hex_0f.Def_Formalism_LatticeTheta_LatticeThetaProofs_GaussSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Asymptotics Complex
open scoped FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
open Formalism Formalism.H
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
theorem solution (t : ℝ) :
    Continuous (fun v : V => (Real.exp (-Real.pi * t * ‖v‖ ^ 2) : ℂ)) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
