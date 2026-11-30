-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AnnulusRing.toRobba_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:59.678989+00:00
-- url     : https://prove2.me/submissions/464587bf-954a-42fd-ac5e-beea1064fcc4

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
theorem _root_.solution : Function.Injective (toRobba : AnnulusRing.halfOpen K r → Robba K) :=
  fun _ _ h => AnnulusRing.ext (congrArg Robba.coeff h)
end GroundTheory.PAdicHodge.AnnulusRing
