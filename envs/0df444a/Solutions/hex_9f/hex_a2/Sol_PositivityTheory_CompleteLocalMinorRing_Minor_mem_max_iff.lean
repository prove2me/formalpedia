-- Prove2me | solution 1 for PositivityTheory.CompleteLocalMinorRing.Minor.mem_max_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:10.368794+00:00
-- url     : https://prove2.me/submissions/08ad4852-d503-4f61-a89f-7cb904851d3b

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Theorems.hex_05.hex_71.Thm_PositivityTheory_CompleteLocalMinorRing_Minor_isUnit_iff_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.CompleteLocalMinorRing PositivityTheory.CompleteLocalMinorRing.Minor
open PowerSeries GlobalTheory.BK Filter Topology
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K]
omit [IsUltrametricDist K]
namespace PositivityTheory.CompleteLocalMinorRing.Minor
theorem _root_.solution [IsLocalRing O] {x : O} :
    x ∈ IsLocalRing.maximalIdeal O ↔ ‖algebraMap O K x‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm (K := K)]
  exact ⟨fun h => lt_of_le_of_ne (norm_algebraMap_le x) h, fun h => h.ne⟩
end PositivityTheory.CompleteLocalMinorRing.Minor
