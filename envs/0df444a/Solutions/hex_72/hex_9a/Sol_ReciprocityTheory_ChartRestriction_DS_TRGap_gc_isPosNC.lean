-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gc_isPosNC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:49:41.464465+00:00
-- url     : https://prove2.me/submissions/6ea8d711-e206-4709-a60b-25446bf97416

import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Theorems.hex_8a.hex_60.Thm_ReciprocityTheory_ChartRestriction_DS_mem_lowerWedge_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (ε : Fin n → Bool) {s : Finset (Fin (n * n))} (hs : s ⊆ lfPhysModes ε) :
    IsPosNC ε (gcPh ε s) := by
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hks, hk0⟩ := Finset.mem_sdiff.1 hk
    have hp := hs hks
    obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective k
    rw [mem_lowerWedge_iff] at hk0
    simp only [lfPhysModes, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at hp ⊢
    have hne : y.1 ≠ y.2 := fun he => by
      have h1 := hp.1
      rw [he, hp.2] at h1
      exact Bool.noConfusion h1
    refine ⟨lt_of_le_of_ne (not_lt.1 fun h' => hk0 ⟨hp.1, hp.2, h'⟩) hne, ?_⟩
    rw [hp.1, hp.2]
    simp
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective k
    have hk0 := (Finset.mem_sdiff.1 hk).1
    rw [mem_lowerWedge_iff] at hk0
    simp only [Equiv.symm_apply_apply]
    refine ⟨hk0.2.2, ?_⟩
    rw [hk0.1, hk0.2.1]
    simp
end ReciprocityTheory.ChartRestriction.DS.TRGap
