-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.UCauchy.gaussNorm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:15:48.906532+00:00
-- url     : https://prove2.me/submissions/28ec75a3-06f3-4b50-8689-540a0deaccb9

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Theorems.hex_26.hex_61.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_weight_sub_le
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le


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
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}
variable {x : ℕ → ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
namespace UCauchy
theorem _root_.solution (hρ : 0 < ρ) (h : UCauchy x ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀, ∀ k ≥ K₀, gaussNorm (limSeq x - x k) ρ ≤ ε := by
  obtain ⟨K₀, hK⟩ := h.weight_sub_le hρ hε
  exact ⟨K₀, fun k hk => gaussNorm_le fun n => hK k hk n⟩
end UCauchy
end GroundTheory.PAdicHodge.Laurent
