-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_PeriodChartData_bundle_period_9fb03edfc816
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:43:04.878654+00:00
-- url     : https://prove2.me/submissions/24243271-f0cb-4fcf-959b-611831a6eddf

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
theorem _root_.solution (z : Fin n → ℂ) (ℓ : Fin a → ℂ) : D.bundle.period z ℓ = D.tau ℓ z := rfl
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.PeriodChartData
