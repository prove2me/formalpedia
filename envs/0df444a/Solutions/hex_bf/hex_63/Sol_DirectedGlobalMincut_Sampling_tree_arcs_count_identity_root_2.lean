-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.tree_arcs_count_identity_root
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:56:28.508425+00:00
-- url     : https://prove2.me/submissions/e3e53c02-d649-4400-9726-b306a17af784

import Mathlib
import Theorems.hex_6a.hex_8d.Thm_DirectedGlobalMincut_Sampling_tree_indegree_one

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hr : r ∈ S) :
    (T ∩ G.enteringArcs S).card +
      (T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S)).card + 1 = S.card := by
  obtain ⟨hsub, hroot, hdeg'⟩ := tree_indegree_one G r T hT
  set s := T.filter (fun e => G.head e ∈ S) with hs
  have hscard : s.card + 1 = S.card := by
    have hmaps : (s : Set (Fin m)).MapsTo G.head (S.erase r) := by
      intro x hx
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      exact Finset.mem_erase.2 ⟨hroot x hx'.1, hx'.2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have : ∑ b ∈ S.erase r, (s.filter (fun a => G.head a = b)).card = (S.erase r).card := by
      rw [Finset.card_eq_sum_ones (S.erase r)]
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hbr, hbS⟩ := Finset.mem_erase.1 hb
      have : s.filter (fun e => G.head e = b) = T.filter (fun e => G.head e = b) := by
        ext e; simp only [hs, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hbS⟩, h2⟩
      rw [this, hdeg' b hbr]
    rw [this, Finset.card_erase_of_mem hr]
    have : 1 ≤ S.card := Finset.card_pos.2 ⟨r, hr⟩
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (fun e => G.tail e ∈ S)
  have e1 : s.filter (fun e => G.tail e ∈ S) =
      T.filter (fun f => G.tail f ∈ S ∧ G.head f ∈ S) := by
    ext e; simp only [hs, Finset.mem_filter]; tauto
  have e2 : s.filter (fun e => ¬ G.tail e ∈ S) = T ∩ G.enteringArcs S := by
    ext e
    simp only [hs, Finset.mem_filter, Finset.mem_inter, Digraph.enteringArcs]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, hsub h1, h3, h2⟩
    · rintro ⟨h1, -, h3, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
  rw [e1, e2] at hsplit
  omega
