-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.UCauchy.convergesAt_of_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:59:04.075643+00:00
-- url     : https://prove2.me/submissions/2580dbef-e93a-4d45-b0fe-e8efcfdcbba2

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
import Theorems.hex_26.hex_61.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_weight_sub_le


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
namespace GroundTheory.PAdicHodge.Laurent
namespace UCauchy
theorem _root_.solution {x : ℕ → ℤ → K} {ρ : ℝ} (hρ : 0 < ρ)
    (h : UCauchy x ρ) {K₁ : ℕ} (hx : ∀ k ≥ K₁, ConvergesAt (x k) ρ) :
    ConvergesAt (limSeq x) ρ := by
  refine tendsto_order.2 ⟨fun e he => Eventually.of_forall fun n => lt_of_lt_of_le he
    (by positivity), fun ε hε => ?_⟩
  obtain ⟨K₀, hK⟩ := h.weight_sub_le hρ (half_pos hε)
  have hev := (hx (max K₀ K₁) (le_max_right _ _)).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hev] with n hn
  have e : limSeq x n = (limSeq x n - x (max K₀ K₁) n) + x (max K₀ K₁) n := by ring
  rw [e]
  calc ‖(limSeq x n - x (max K₀ K₁) n) + x (max K₀ K₁) n‖ * ρ ^ n
      ≤ max (‖limSeq x n - x (max K₀ K₁) n‖ * ρ ^ n) (‖x (max K₀ K₁) n‖ * ρ ^ n) := by
        rw [← max_mul_of_nonneg _ _ (by positivity)]
        exact mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)
    _ < ε := max_lt ((hK _ (le_max_left _ _) n).trans_lt (half_lt_self hε))
        (hn.trans (half_lt_self hε))
end UCauchy
end GroundTheory.PAdicHodge.Laurent
