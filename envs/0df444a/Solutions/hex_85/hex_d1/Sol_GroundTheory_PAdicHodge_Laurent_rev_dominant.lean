-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.rev_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:48:47.293453+00:00
-- url     : https://prove2.me/submissions/d9be5c8d-9d7e-4fb4-b163-d928deae5bff

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_19.hex_55.Thm_GroundTheory_PAdicHodge_Laurent_weight_rev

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
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hτ : 0 < τ) {N : ℤ} (hdom : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P N‖ * τ ^ N) :
    ∀ i, ‖rev P i‖ * τ⁻¹ ^ i ≤ ‖rev P (-N)‖ * τ⁻¹ ^ (-N) := fun i => by
  rw [weight_rev hτ, weight_rev hτ, neg_neg]; exact hdom (-i)
end GroundTheory.PAdicHodge.Laurent
