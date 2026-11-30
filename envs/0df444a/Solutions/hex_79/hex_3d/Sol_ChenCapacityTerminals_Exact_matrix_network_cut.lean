-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.matrix_network_cut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:49:37.01089+00:00
-- url     : https://prove2.me/submissions/8caa41b1-67f5-40c8-a7d7-78f403bb9f29

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma ov_list_sum {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma ov_bridge {n : ℕ} (cap : Fin n → Fin n → ℝ) (X : Finset (Fin n)) :
    cut ⟨(univ : Finset (Fin n)).image Fin.val, (univ : Finset (Fin n)).toList.flatMap fun u =>
        (univ : Finset (Fin n)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩ (X.image Fin.val) =
      ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
  unfold cut weight
  rw [ov_list_sum]
  simp only [List.map_map, Function.comp_def]
  rw [Finset.sum_map_toList]
  have hmem : ∀ u : Fin n, u.val ∈ X.image Fin.val ↔ u ∈ X := fun u => by
    simp only [mem_image]
    exact ⟨fun ⟨w, hw, hwe⟩ => (Fin.ext hwe) ▸ hw, fun h => ⟨u, h, rfl⟩⟩
  have hin : ∀ u : Fin n, u.val ∈ (univ : Finset (Fin n)).image Fin.val \ X.image Fin.val ↔ u ∉ X :=
    fun u => by
      rw [mem_sdiff, hmem]
      exact ⟨fun h => h.2, fun h => ⟨mem_image_of_mem _ (mem_univ u), h⟩⟩
  simp only [Finset.sum_map_toList, hin, hmem]
  rw [Finset.sum_comm]
  have hy : ∀ y, (∑ x, if x ∉ X ∧ y ∈ X then cap x y else 0) =
      if y ∈ X then ∑ x ∈ univ \ X, cap x y else 0 := by
    intro y
    split_ifs with hyX
    · rw [← Finset.sum_filter]; congr 1; ext x; simp [hyX]
    · simp [hyX]
  simp_rw [hy]
  rw [← Finset.sum_filter]; congr 1; ext x; simp

theorem solution (n : ℕ) (cap : Fin n → Fin n → ℝ) :
    let G : Network := ⟨(univ : Finset (Fin n)).image Fin.val,
      (univ : Finset (Fin n)).toList.flatMap fun u =>
        (univ : Finset (Fin n)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    -- the cut of (the image of) X is the capacity entering X in the matrix
    (∀ X : Finset (Fin n), cut G (X.image Fin.val) = ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v) ∧
    -- every vertex subset is the image of its preimage
    (∀ Y ⊆ G.vertices, Y = (univ.filter fun v : Fin n => v.val ∈ Y).image Fin.val) ∧
    -- validity is exactly nonnegativity of the matrix
    (G.Valid ↔ ∀ u v, 0 ≤ cap u v) := by
  intro G
  refine ⟨ov_bridge cap, ?_, ?_⟩
  · intro Y hY
    ext m
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hm
      obtain ⟨v, -, hv⟩ := mem_image.1 (hY hm)
      exact ⟨v, hv ▸ hm, hv⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  · constructor
    · intro hV u v
      have hmem : (⟨u.val, v.val, cap u v⟩ : Arc) ∈ G.arcs := by
        simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and]
        exact ⟨u, v, rfl⟩
      exact (hV _ hmem).2.2
    · intro hc a ha
      simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
      obtain ⟨u, v, rfl⟩ := ha
      exact ⟨mem_image_of_mem _ (mem_univ u), mem_image_of_mem _ (mem_univ v), hc u v⟩
