-- Prove2me | solution 1 for GlobalTheory.T.tempered_functional_seminorm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:58.711742+00:00
-- url     : https://prove2.me/submissions/bedcee76-f49c-4b12-a355-45cc5d3ad0a8

import Mathlib
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalSeminormBound
import Mathlib
import Definitions.hex_6d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalSeminormBoundStatement
import Theorems.hex_75.hex_3a.Thm_GlobalTheory_schwartz_clm_bound_finite_seminorm_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (T : SchwartzMap D ℂ →L[ℂ] ℂ),
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : SchwartzMap D ℂ,
      ‖T φ‖ ≤ C * ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), SchwartzMap.seminorm ℂ m n φ := by
  first | exact @GlobalTheory.schwartz_clm_bound_finite_seminorm_sum | exact GlobalTheory.schwartz_clm_bound_finite_seminorm_sum | (intros; apply GlobalTheory.schwartz_clm_bound_finite_seminorm_sum <;> assumption)
end _root_.GlobalTheory.T
