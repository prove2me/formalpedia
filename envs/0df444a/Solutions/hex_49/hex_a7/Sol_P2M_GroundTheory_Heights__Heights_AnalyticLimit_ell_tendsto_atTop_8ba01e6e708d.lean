-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_ell_tendsto_atTop_8ba01e6e708d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:05:41.665801+00:00
-- url     : https://prove2.me/submissions/5bb064eb-53c9-4e37-8ae3-5e051ae1939d

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution : Tendsto ell (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
end GroundTheory.Heights₂.Heights.AnalyticLimit
