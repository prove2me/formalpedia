-- Prove2me | solution 1 for GlobalTheory.T.lSeriesSummable_bounded_mul_of_summable_sq_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:31.237432+00:00
-- url     : https://prove2.me/submissions/a5bee99a-64a7-4d09-879e-3d1b67ea679b

import Mathlib
import Definitions.hex_34.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableBoundedMulOfSummableNormSq
import Mathlib
import Definitions.hex_d8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableBoundedMulOfSummableNormSqStatement
import Theorems.hex_79.hex_92.Thm_GlobalTheory_lSeriesSummable_bounded_mul_of_summable_normSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (θ g : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ n, ‖θ n‖ ≤ 1) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → LSeriesSummable (fun n : ℕ => θ n * g n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) := by
  first | exact @GlobalTheory.lSeriesSummable_bounded_mul_of_summable_normSq | exact GlobalTheory.lSeriesSummable_bounded_mul_of_summable_normSq | (intros; apply GlobalTheory.lSeriesSummable_bounded_mul_of_summable_normSq <;> assumption)
end _root_.GlobalTheory.T
