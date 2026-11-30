-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.continuous_uToLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:18:29.672553+00:00
-- url     : https://prove2.me/submissions/8d71f2da-2819-4d79-b94b-8df4569bae62

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_11.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_IntegralGaussEOmPhiOmE
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Theorems.hex_d6.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_PolarCoordinateComparison_continuous_skMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
theorem _root_.solution (N : ℕ) : Continuous (uToLie (N := N)) := by
  show Continuous fun x : UCo N => (⟨uToLieMat x, uToLieMat_mem x⟩ : Formalism.BasicNotions.lieU N 0)
  exact Continuous.subtype_mk ((continuous_skMat N).matrix_reindex _ _) _
end ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
