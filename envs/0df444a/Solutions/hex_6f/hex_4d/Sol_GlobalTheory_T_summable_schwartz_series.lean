-- Prove2me | solution 1 for GlobalTheory.T.summable_schwartz_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:06:47.373545+00:00
-- url     : https://prove2.me/submissions/6e369a2a-c066-419f-8ae0-f0c3d01ba972

import Mathlib
import Definitions.hex_5a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzSeries
import Mathlib
import Definitions.hex_f6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzSeriesStatement
import Theorems.hex_89.hex_99.Thm_GlobalTheory_SchwartzSum_hasSum_of_summable_seminorms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type}
    (u : ι → SchwartzMap V ℂ), (∀ k n : ℕ, Summable (fun i => SchwartzMap.seminorm ℂ k n (u i))) →
    ∃ F : SchwartzMap V ℂ, (∀ x, HasSum (fun i => u i x) (F x)) ∧
      ∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, HasSum (fun i => T (u i)) (T F) := by
  first | exact @GlobalTheory.SchwartzSum.hasSum_of_summable_seminorms | exact GlobalTheory.SchwartzSum.hasSum_of_summable_seminorms | (intros; apply GlobalTheory.SchwartzSum.hasSum_of_summable_seminorms <;> assumption)
end _root_.GlobalTheory.T
