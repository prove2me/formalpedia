-- Prove2me | solution 1 for LefebvreLemmas.comb_tournament_exists_king
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:39:02.768487+00:00
-- url     : https://prove2.me/submissions/a28e92b9-c15b-41f3-bd85-09930fe6cc1b

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 0 < n) (T : Fin n → Fin n → Prop) [DecidableRel T]
    (htot : ∀ u v, u ≠ v → T u v ∨ T v u) (hanti : ∀ u v, T u v → ¬ T v u) :
    ∃ k, ∀ v, v ≠ k → T k v ∨ ∃ w, T k w ∧ T w v := by
  -- a vertex of maximum out-degree is a king
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun u => (Finset.univ.filter (T u)).card) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨k, fun v hvk => ?_⟩
  by_contra! h
  obtain ⟨hkv, hno⟩ := h
  have hvk' : T v k := (htot v k hvk).resolve_right hkv
  -- otherwise v beats k and everything k beats
  have hsub : insert k (Finset.univ.filter (T k)) ⊆ Finset.univ.filter (T v) := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_filter] at hw
    rw [Finset.mem_filter]
    rcases hw with rfl | ⟨-, hkw⟩
    · exact ⟨Finset.mem_univ _, hvk'⟩
    · refine ⟨Finset.mem_univ _, ?_⟩
      have hwv : w ≠ v := by
        rintro rfl
        exact hkv hkw
      exact (htot v w hwv.symm).resolve_right (hno w hkw)
  have hknot : k ∉ Finset.univ.filter (T k) := by
    rw [Finset.mem_filter]
    exact fun h => hanti k k h.2 h.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hknot] at hc
  have hmax := hk v (Finset.mem_univ _)
  omega
