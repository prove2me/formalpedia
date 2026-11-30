-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AnnulusRing.toRobba_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:02.53145+00:00
-- url     : https://prove2.me/submissions/1361da67-d348-49dd-81c9-8564570c0130

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne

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
open GroundTheory.PAdicHodge.AnnulusRing
variable {r : ℝ} [Fact (r < 1)]
namespace GroundTheory.PAdicHodge.AnnulusRing
theorem _root_.solution {s : ℝ} [Fact (s < 1)] (hrs : r ≤ s) (f : AnnulusRing.halfOpen K r) :
    toRobba (restrict (J := Set.Ico s 1) (Set.Ico_subset_Ico_left hrs) f) = toRobba f := rfl
end GroundTheory.PAdicHodge.AnnulusRing
