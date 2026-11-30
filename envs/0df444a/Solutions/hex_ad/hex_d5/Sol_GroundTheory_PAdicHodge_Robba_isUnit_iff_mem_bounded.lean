-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.isUnit_iff_mem_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:23.180134+00:00
-- url     : https://prove2.me/submissions/a1099301-9747-4274-a1ba-5a6b60981332

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Theorems.hex_0c.hex_9f.Thm_GroundTheory_PAdicHodge_Robba_isUnit_of_mem_bounded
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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
variable [IsDiscreteValuationRing (normInteger K)]
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f : Robba K} : IsUnit f ↔ f ∈ bounded K ∧ f ≠ 0 := by
  refine ⟨fun h => ?_, fun h => isUnit_of_mem_bounded h.1 h.2⟩
  obtain ⟨g, rfl⟩ := isUnit_iff.1 h
  exact ⟨(g : bounded K).2, h.ne_zero⟩
end GroundTheory.PAdicHodge.Robba
