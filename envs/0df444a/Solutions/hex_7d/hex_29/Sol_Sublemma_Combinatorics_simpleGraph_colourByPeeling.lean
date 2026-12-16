-- Prove2me | solution 1 for Sublemma.Combinatorics.simpleGraph_colourByPeeling
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:11:48.595668+00:00
-- url     : https://prove2.me/submissions/035cdc16-ff52-45e8-9731-5ea7e308e1e5

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
theorem solution {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) (S : Finset V) (core : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, k ≤ (T.filter (G.Adj v)).card) → ∃ c : V → Fin k, ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → c u ≠ c v) : ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · by_cases hmin : ∀ v ∈ S, k ≤ (S.filter (G.Adj v)).card
      · exact core S (Finset.Subset.refl _) hS hmin
      · simp only [not_forall, not_le] at hmin
        obtain ⟨v, hv, hlt⟩ := hmin
        obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
          (fun T hT => core T (hT.trans (Finset.erase_subset _ _)))
        have hex : ∃ i : Fin k, i ∉ (S.filter (G.Adj v)).image c := by
          by_contra h
          simp only [not_exists, not_not] at h
          have h1 : Finset.range k ⊆ ((S.filter (G.Adj v)).image c).image (fun i : Fin k => i.val) := by
            intro j hj
            exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 hj⟩, h _, rfl⟩
          have h2 := Finset.card_le_card h1
          have h3 := Finset.card_image_le (s := S.filter (G.Adj v)) (f := c)
          have h4 := Finset.card_image_le (s := (S.filter (G.Adj v)).image c) (f := fun i : Fin k => i.val)
          rw [Finset.card_range] at h2
          omega
        obtain ⟨i, hi⟩ := hex
        refine ⟨Function.update c v i, ?_⟩
        intro u hu w hw huw
        by_cases hu' : u = v
        · subst hu'
          have hwv : w ≠ u := fun h => G.loopless.irrefl u (h ▸ huw)
          rw [Function.update_self, Function.update_of_ne hwv]
          intro h; apply hi
          exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, huw⟩, h.symm⟩
        · by_cases hw' : w = v
          · subst hw'
            rw [Function.update_self, Function.update_of_ne hu']
            intro h; apply hi
            exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, huw.symm⟩, h⟩
          · rw [Function.update_of_ne hu', Function.update_of_ne hw']
            exact hc u (Finset.mem_erase.2 ⟨hu', hu⟩) w (Finset.mem_erase.2 ⟨hw', hw⟩) huw
    · refine ⟨fun _ => ⟨0, hk⟩, ?_⟩
      intro u hu; exact absurd ⟨u, hu⟩ hS

