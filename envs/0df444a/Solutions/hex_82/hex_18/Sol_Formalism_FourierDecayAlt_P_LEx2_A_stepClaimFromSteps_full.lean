-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LEx2.A.stepClaimFromSteps_full
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:36:43.570466+00:00
-- url     : https://prove2.me/submissions/e278eae3-ba23-459c-8912-d87cbd150b01

import Definitions.hex_cf.hex_73.Def_Formalism_HermitianCurvature_StatementLE
import Definitions.hex_8c.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftBound
import Theorems.hex_00.hex_48.Thm_Formalism_FourierDecayAlt_P_LEx2_A_dsMeas
import Theorems.hex_84.hex_8b.Thm_Formalism_FourierDecayAlt_P_LEx2_A_stepClaimFromSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LEx2 Formalism.FourierDecayAlt.P.LEx2.A
open Formalism.FourierDecayAlt.LE
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LEx2.A
theorem _root_.solution : StepClaimFromSteps := stepClaimFromSteps dsMeas
end Formalism.FourierDecayAlt.P.LEx2.A
