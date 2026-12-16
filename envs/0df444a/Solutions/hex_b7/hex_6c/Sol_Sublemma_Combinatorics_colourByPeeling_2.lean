-- Prove2me | solution 2 for Sublemma.Combinatorics.colourByPeeling
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T04:49:15.728389+00:00
-- url     : https://prove2.me/submissions/615a0e35-1b77-41ef-993c-4782708e1df4

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

theorem solution {α : Type*} {R : α → α → Prop} [DecidableRel R] {k : ℕ}
    (hsymm : Std.Symm R) (hirr : Std.Irrefl R) (hk : 0 < k) (S : Finset α)
    (core : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, k ≤ (T.filter (R v)).card) →
      ∃ c : α → Fin k, ∀ u ∈ T, ∀ v ∈ T, R u v → c u ≠ c v) :
    ∃ c : α → Fin k, ∀ u ∈ S, ∀ v ∈ S, R u v → c u ≠ c v := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    by_cases h : ∀ v ∈ S, k ≤ (S.filter (R v)).card
    · exact core S (Finset.Subset.refl S) hS h
    push Not at h
    obtain ⟨x, hx, hdeg⟩ := h
    obtain ⟨c, hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
      (fun T hT => core T (hT.trans (Finset.erase_subset x S)))
    have hlt : ((S.filter (R x)).image c).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hdeg
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have fresh (v) (hv : v ∈ S) (h : R x v) : a ≠ c v :=
      fun e => ha (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩, e.symm⟩)
    refine ⟨Function.update c x a, ?_⟩
    intro u hu v hv huv
    by_cases hux : u = x
    · subst u
      have hvx : v ≠ x := fun e => hirr.irrefl x (e ▸ huv)
      simpa [hvx] using fresh v hv huv
    by_cases hvx : v = x
    · subst v
      simpa [hux] using (fresh u hu (hsymm.symm _ _ huv)).symm
    simpa [hux, hvx] using hc u (Finset.mem_erase.mpr ⟨hux, hu⟩) v
      (Finset.mem_erase.mpr ⟨hvx, hv⟩) huv
