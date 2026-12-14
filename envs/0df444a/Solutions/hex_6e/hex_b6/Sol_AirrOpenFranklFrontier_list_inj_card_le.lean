-- Prove2me | solution 1 for AirrOpenFranklFrontier.list_inj_card_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:22:10.596145+00:00
-- url     : https://prove2.me/submissions/cb9c8515-42f1-4aab-a1a7-eff2857e22d1

import Definitions.hex_ac.hex_e8.Def_AirrOpenFranklFrontier

open AirrOpenFranklFrontier

theorem solution {α : Type} {l1 l2 : List α} (f : α → α)
    (hnd : l1.Nodup)
    (hmem : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ⟨ha_not_t, ht_nd⟩ := List.nodup_cons.mp hnd
    have hfa_in : f a ∈ l2 := hmem a (List.mem_cons_self ..)
    have hsplit := List.append_of_mem hfa_in
    rcases hsplit with ⟨l2a, l2b, hl2⟩
    have hsub : ∀ x ∈ t, f x ∈ l2a ++ l2b := by
      intro x hx
      have hfx : f x ∈ l2 := hmem x (List.mem_cons_of_mem a hx)
      rw [hl2] at hfx
      simp only [List.mem_append, List.mem_cons] at hfx ⊢
      rcases hfx with h | h | h
      · exact Or.inl h
      · exfalso
        have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) h
        exact ha_not_t (hxa ▸ hx)
      · exact Or.inr h
    have hinj_t : ∀ x ∈ t, ∀ y ∈ t, f x = f y → x = y :=
      fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
    have hlen := ih ht_nd hsub hinj_t
    rw [hl2]
    simp only [List.length_append, List.length_cons] at hlen ⊢
    omega
