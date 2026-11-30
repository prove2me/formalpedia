-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_Y_ofBundled_76d161414754
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:36:51.746289+00:00
-- url     : https://prove2.me/submissions/aa55fa80-8300-43ba-9a1e-b1a980350c32

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PeriodChartData
variable (D : GroundTheory.Heights₂.Heights.PeriodChartData)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PeriodChartData
theorem _root_.solution (z : Fin D.n → ℂ) : (ofBundled D).Y z = D.Y z :=
  (chartImag_eq_chartY _ _ _ _).symm
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PeriodChartData
