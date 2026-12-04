-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.JSW.fsv_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:09:52.311068+00:00
-- url     : https://prove2.me/submissions/3e53b669-046a-4334-b957-f5c796b7b03f

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
import Theorems.hex_61.hex_23.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_hasFDerivAt_exponential_character

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.JSW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE.JSW
theorem _root_.solution (s t : ℂ) : DifferentiableAt ℝ (fsv s) t :=
  (hasFDerivAt_exponential_character s t).choose_spec.1.differentiableAt
end Formalism.FourierDecayAlt.P.CutSE.JSW
