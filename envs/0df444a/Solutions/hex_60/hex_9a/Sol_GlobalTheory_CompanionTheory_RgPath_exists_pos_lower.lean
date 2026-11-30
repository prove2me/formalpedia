-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgPath.exists_pos_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:41:34.180376+00:00
-- url     : https://prove2.me/submissions/1fb664f1-7d47-4d9b-88aa-da122fd65759

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_00.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GoodPathReplicate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgPath
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RgPath
theorem _root_.solution {ι : Type*} [Finite ι] (g : ι → ℝ) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, 0 < g i → e ≤ g i := by
  classical
  cases nonempty_fintype ι
  by_cases hS : (Finset.univ.filter fun i => 0 < g i).Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ g hS
    exact ⟨g i, (Finset.mem_filter.1 hi).2,
      fun j hj => hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
  · exact ⟨1, one_pos, fun j hj => (hS ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩).elim⟩
end GlobalTheory.CompanionTheory.RgPath
