-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartChange_measurableSet_zeroSet_diff_523cff7b1a84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T02:48:15.748942+00:00
-- url     : https://prove2.me/submissions/fbec46e2-4a35-4aef-b05b-f6337f582b49

import Mathlib
import Definitions.hex_4f.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StVarIntChartChange
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_30.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeLocal
import Definitions.hex_62.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLinearNoetherNormalization
import Definitions.hex_59.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPosPartSplit
import Definitions.hex_9e.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PIntegralIndependent
import Definitions.hex_eb.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntChartChange
import Theorems.hex_e2.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_ChartChange_measurableSet_linEval_eq_zero_241bbb0296c8
import Theorems.hex_eb.hex_90.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_isClosed_zeroSet_b1e5ce62660e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartChange
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartChange
theorem _root_.solution (J : Ideal (MvPolynomial (Fin n) ℂ)) (u : Fin n → ℂ) :
    MeasurableSet (zeroSet J \ {x | linEval u x = 0}) :=
  (SheetSumMeasurable.isClosed_zeroSet J).measurableSet.diff (measurableSet_linEval_eq_zero u)
end GroundTheory.Heights₂.Heights.ChartChange
