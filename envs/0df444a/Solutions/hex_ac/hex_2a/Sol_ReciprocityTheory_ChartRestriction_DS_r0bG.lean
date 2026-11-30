-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.r0bG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:40.915718+00:00
-- url     : https://prove2.me/submissions/80ea0fad-fdf7-42b0-9e5a-75795953dc4a

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_a5.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ClassTwoEntries
import Theorems.hex_d5.hex_b7.Thm_Formalism_REAL_integral_right_derivative_zero
import Theorems.hex_a8.hex_d5.Thm_Formalism_REAL_log_frobenius_lipschitz_holds
import Theorems.hex_93.hex_b9.Thm_Formalism_REAL_square_integrable_of_lipschitz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution : Formalism.REAL.SmoothVectorGrowthBound :=
  Formalism.REAL.square_integrable_of_lipschitz Formalism.REAL.log_frobenius_lipschitz_holds Formalism.REAL.integral_right_derivative_zero
end ReciprocityTheory.ChartRestriction.DS
