-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.norm_outDiv_snd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:32:37.050189+00:00
-- url     : https://prove2.me/submissions/9f581cf0-0551-4e30-a685-4ef5e5f7b52d

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
import Theorems.hex_5c.hex_35.Thm_GroundTheory_PAdicHodge_Laurent_outDiv_snd_weight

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
variable {h : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hτ : 0 < τ) (hPH : P H ≠ 0)
    (hout : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P H‖ * τ ^ H) (k : ℕ) (j : ℤ) :
    ‖h (H + k) * (outDiv P H k).2 j‖ ≤ ‖h (H + k)‖ * τ ^ (H + (k : ℤ)) / τ ^ j := by
  rw [norm_mul, le_div_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (outDiv_snd_weight hτ hPH hout k j) (norm_nonneg _)
end GroundTheory.PAdicHodge.Laurent
