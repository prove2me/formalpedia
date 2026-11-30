-- Prove2me | solution 1 for GlobalTheory.Core.Rk.room_le_and_share_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:36:19.339926+00:00
-- url     : https://prove2.me/submissions/4a975ab1-2b36-4b1a-9f42-6e8f89b1e8b2

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
namespace GlobalTheory.Core.Rk
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ x₁ : ℝ, ∀ x, x₁ ≤ x → C * x ^ ε ≤ x ^ (13 * ε) ∧ x ^ (-(12 * ε)) ≤ 1 / 2 := by
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop (by linarith : 0 < 12 * ε)).eventually_ge_atTop (max C 2)).and (Filter.eventually_gt_atTop (0 : ℝ)))
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨h1, h0⟩ := hx₁ x hx
  have e : x ^ (13 * ε) = x ^ (12 * ε) * x ^ ε := by rw [← Real.rpow_add h0]; ring_nf
  refine ⟨?_, ?_⟩
  · rw [e]
    exact mul_le_mul_of_nonneg_right (le_of_max_le_left h1) (Real.rpow_pos_of_pos h0 _).le
  · rw [Real.rpow_neg h0.le, one_div]
    exact inv_anti₀ (by norm_num) (le_of_max_le_right h1)
end GlobalTheory.Core.Rk
