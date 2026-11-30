-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_ne_d92e68e3609b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:52:54.189317+00:00
-- url     : https://prove2.me/submissions/ce996fe5-ec24-48b0-bd30-53fa88c437ae

import Mathlib
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLaplacianLogGrowth
import Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
import Theorems.hex_e3.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_mem_1197d4948014
import Theorems.hex_1f.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_mem_mcPts_bot_9fd985db28fb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
theorem _root_.solution {L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ)} {v : Fin (1 + 1) → ℂ}
    (hv : v ≠ 0) : ∃ i, lineLift (L v) ⟨(), i⟩ ≠ 0 :=
  (mem_mcPts_bot _).1 (lineLift_mem ((L.map_ne_zero_iff).mpr hv))
end GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart
