-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_bundle_B_9e797960774c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:42:28.509794+00:00
-- url     : https://prove2.me/submissions/4c297f29-7732-4203-9a2c-d8bec6b54bac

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
variable {n a g m k : ℕ} (D : PeriodChartData n a g m k)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PeriodChartData
theorem _root_.solution : D.bundle.B = D.B := rfl
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PeriodChartData
