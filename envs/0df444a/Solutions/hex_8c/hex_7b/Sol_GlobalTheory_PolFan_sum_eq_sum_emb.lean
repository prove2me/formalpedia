-- Prove2me | solution 1 for GlobalTheory.PolFan.sum_eq_sum_emb
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T04:13:03.769267+00:00
-- url     : https://prove2.me/submissions/55084dc4-1db2-4c5b-a8ef-e635470641b8

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
theorem solution {M : Type} [AddCommMonoid M] {m k : ℕ} (s : Fin k ↪ Fin m) (g : Fin m → M)
    (h : ∀ i, g i ≠ 0 → ∃ j, s j = i) : ∑ i, g i = ∑ j, g (s j) := by
  rw [← Finset.sum_map Finset.univ s g]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  by_contra hne
  obtain ⟨j, rfl⟩ := h i hne
  exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ j))
