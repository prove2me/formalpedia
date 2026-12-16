-- Prove2me | solution 1 for Sublemma.Combinatorics.colourByPeeling
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:11:24.109459+00:00
-- url     : https://prove2.me/submissions/c66302e2-7a65-4a38-87bb-c46e211dcd8a

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
theorem solution {α : Type*} {R : α → α → Prop} [DecidableRel R] {k : ℕ} (hsymm : Std.Symm R) (hirr : Std.Irrefl R) (hk : 0 < k) (S : Finset α) (core : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, k ≤ (T.filter (R v)).card) → ∃ c : α → Fin k, ∀ u ∈ T, ∀ v ∈ T, R u v → c u ≠ c v) : ∃ c : α → Fin k, ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.Nonempty
    · by_cases hmin : ∀ v ∈ S, k ≤ (S.filter (R v)).card
      · exact core S (Finset.Subset.refl _) hS hmin
      · simp only [not_forall, not_le] at hmin
        obtain ⟨v, hv, hlt⟩ := hmin
        obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
          (fun T hT => core T (hT.trans (Finset.erase_subset _ _)))
        have hex : ∃ i : Fin k, i ∉ (S.filter (R v)).image c := by
          by_contra h
          simp only [not_exists, not_not] at h
          have h1 : Finset.range k ⊆ ((S.filter (R v)).image c).image (fun i : Fin k => i.val) := by
            intro j hj
            exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 hj⟩, h _, rfl⟩
          have h2 := Finset.card_le_card h1
          have h3 := Finset.card_image_le (s := S.filter (R v)) (f := c)
          have h4 := Finset.card_image_le (s := (S.filter (R v)).image c) (f := fun i : Fin k => i.val)
          rw [Finset.card_range] at h2
          omega
        obtain ⟨i, hi⟩ := hex
        refine ⟨Function.update c v i, ?_⟩
        intro u hu w hw huw
        by_cases hu' : u = v
        · subst hu'
          have hwv : w ≠ u := fun h => hirr.irrefl u (h ▸ huw)
          rw [Function.update_self, Function.update_of_ne hwv]
          intro h; apply hi
          exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, huw⟩, h.symm⟩
        · by_cases hw' : w = v
          · subst hw'
            rw [Function.update_self, Function.update_of_ne hu']
            intro h; apply hi
            exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, hsymm.symm _ _ huw⟩, h⟩
          · rw [Function.update_of_ne hu', Function.update_of_ne hw']
            exact hc u (Finset.mem_erase.2 ⟨hu', hu⟩) w (Finset.mem_erase.2 ⟨hw', hw⟩) huw
    · refine ⟨fun _ => ⟨0, hk⟩, ?_⟩
      intro u hu; exact absurd ⟨u, hu⟩ hS

