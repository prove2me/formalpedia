-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.isUnit_iff_isUnit_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:03:06.919959+00:00
-- url     : https://prove2.me/submissions/5d204df9-5f3b-41c3-9602-6b676e63a4d6

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Theorems.hex_1c.hex_0c.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff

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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f : Robba K} :
    IsUnit f ↔ ∃ hf : f ∈ bounded K, IsUnit (⟨f, hf⟩ : bounded K) := by
  rw [isUnit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(g : bounded K).2, g.isUnit⟩
  · rintro ⟨hf, u, hu⟩
    exact ⟨u, by rw [hu]⟩
end GroundTheory.PAdicHodge.Robba
