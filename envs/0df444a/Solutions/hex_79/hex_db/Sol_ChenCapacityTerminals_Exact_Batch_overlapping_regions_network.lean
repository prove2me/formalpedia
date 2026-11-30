-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.overlapping_regions_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:49:38.322505+00:00
-- url     : https://prove2.me/submissions/35fb85f6-fe71-4469-b1b7-d72c989585cf

import Theorems.hex_55.hex_b6.Thm_ChenCapacityTerminals_Exact_Batch_overlapping_regions_example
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

theorem solution :
    -- root q = 0, terminals 1, 2, 3, 4, nontarget x = 5
    let cap : Fin 6 → Fin 6 → ℝ := fun u v =>
      if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0
    -- one arc record for every ordered pair of vertices
    let G : Network := ⟨(univ : Finset (Fin 6)).image Fin.val, (univ : Finset (Fin 6)).toList.flatMap fun u =>
      (univ : Finset (Fin 6)).toList.map fun v => (⟨u.val, v.val, cap u v⟩ : Arc)⟩
    G.Valid ∧
    -- with U = 5, {x,1,2} is the unique minimizer of f(X) - U |J₁ ∩ X| over rooted sides, J₁ = {1,2}
    (∀ X, RootSide G 0 X →
      cut G {5, 1, 2} - 5 * ((({1, 2} : Finset ℕ) ∩ {5, 1, 2}).card : ℝ) ≤
        cut G X - 5 * ((({1, 2} : Finset ℕ) ∩ X).card : ℝ) ∧
      (cut G X - 5 * ((({1, 2} : Finset ℕ) ∩ X).card : ℝ) =
        cut G {5, 1, 2} - 5 * ((({1, 2} : Finset ℕ) ∩ {5, 1, 2}).card : ℝ) → X = {5, 1, 2})) ∧
    -- ... and {x,3,4} is the unique minimizer for J₂ = {3,4}
    (∀ X, RootSide G 0 X →
      cut G {5, 3, 4} - 5 * ((({3, 4} : Finset ℕ) ∩ {5, 3, 4}).card : ℝ) ≤
        cut G X - 5 * ((({3, 4} : Finset ℕ) ∩ X).card : ℝ) ∧
      (cut G X - 5 * ((({3, 4} : Finset ℕ) ∩ X).card : ℝ) =
        cut G {5, 3, 4} - 5 * ((({3, 4} : Finset ℕ) ∩ {5, 3, 4}).card : ℝ) → X = {5, 3, 4})) ∧
    -- every terminal i has a minimum q-to-i sink side {i, x} of value two
    (∀ i ∈ ({1, 2, 3, 4} : Finset ℕ), OptimalPair G 0 i {i, 5} ∧ cut G {i, 5} = 2) := by
  intro cap G
  obtain ⟨h1, h2, -, -, h4⟩ := ChenCapacityTerminals.Exact.Batch.overlapping_regions_example
  beta_reduce at h1 h2 h4
  have hbr := ov_bridge cap
  -- the integer objective of the abstract example, cast to ℝ
  have hcast : ∀ X : Finset (Fin 6),
      (Int.cast (X.sum fun v => (univ \ X).sum fun u =>
        (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) : ℝ) =
        ∑ v ∈ X, ∑ u ∈ univ \ X, cap u v := by
    intro X; push_cast; rfl
  have himg : ∀ Y ⊆ G.vertices, Y = (univ.filter fun v : Fin 6 => v.val ∈ Y).image Fin.val := by
    intro Y hY
    ext n
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hn
      obtain ⟨v, -, hv⟩ := mem_image.1 (hY hn)
      exact ⟨v, hv ▸ hn, hv⟩
    · rintro ⟨v, hv, rfl⟩; exact hv
  have hinter : ∀ (J X : Finset (Fin 6)),
      ((J.image Fin.val) ∩ (X.image Fin.val)).card = (J ∩ X).card := by
    intro J X
    rw [← Finset.image_inter_of_injOn _ _ (Fin.val_injective.injOn)]
    exact card_image_of_injective _ Fin.val_injective
  have e512 : ({5, 1, 2} : Finset ℕ) = ({5, 1, 2} : Finset (Fin 6)).image Fin.val := by decide
  have e534 : ({5, 3, 4} : Finset ℕ) = ({5, 3, 4} : Finset (Fin 6)).image Fin.val := by decide
  have e12 : ({1, 2} : Finset ℕ) = ({1, 2} : Finset (Fin 6)).image Fin.val := by decide
  have e34 : ({3, 4} : Finset ℕ) = ({3, 4} : Finset (Fin 6)).image Fin.val := by decide
  have hz : ∀ Y ⊆ G.vertices, 0 ∉ Y → (0 : Fin 6) ∉ (univ.filter fun v : Fin 6 => v.val ∈ Y) := by
    intro Y _ h; simpa using h
  -- region statement transfer
  have region : ∀ (J R : Finset (Fin 6)),
      (∀ X : Finset (Fin 6), (0 : Fin 6) ∉ X →
        (R.sum fun v => (univ \ R).sum fun u =>
          (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) -
            5 * (J ∩ R).card ≤
          (X.sum fun v => (univ \ X).sum fun u =>
            (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) -
            5 * (J ∩ X).card ∧
        ((X.sum fun v => (univ \ X).sum fun u =>
            (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) -
            5 * (J ∩ X).card =
          (R.sum fun v => (univ \ R).sum fun u =>
            (if u = 0 ∧ v ≠ 0 then 1 else if u = 5 ∧ 1 ≤ v.val ∧ v.val ≤ 4 then 10 else 0 : ℤ)) -
            5 * (J ∩ R).card → X = R)) →
      ∀ X, RootSide G 0 X →
        cut G (R.image Fin.val) - 5 * (((J.image Fin.val) ∩ (R.image Fin.val)).card : ℝ) ≤
          cut G X - 5 * (((J.image Fin.val) ∩ X).card : ℝ) ∧
        (cut G X - 5 * (((J.image Fin.val) ∩ X).card : ℝ) =
          cut G (R.image Fin.val) - 5 * (((J.image Fin.val) ∩ (R.image Fin.val)).card : ℝ) →
            X = R.image Fin.val) := by
    intro J R hJR X hX
    obtain ⟨hXV, -, hX0⟩ := hX
    set X' := univ.filter fun v : Fin 6 => v.val ∈ X
    have hXe : X = X'.image Fin.val := himg X hXV
    obtain ⟨hle, heq⟩ := hJR X' (hz X hXV hX0)
    rw [hXe, hbr, hbr, hinter, hinter, ← hcast, ← hcast]
    constructor
    · exact_mod_cast hle
    · intro h
      have : X' = R := heq (by exact_mod_cast h)
      rw [this]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [G, List.mem_flatMap, List.mem_map, Finset.mem_toList, mem_univ, true_and] at ha
    obtain ⟨u, v, rfl⟩ := ha
    refine ⟨mem_image_of_mem _ (mem_univ u), mem_image_of_mem _ (mem_univ v), ?_⟩
    simp only [cap]; split_ifs <;> norm_num
  · intro X hX
    have := region {1, 2} {5, 1, 2} h1 X hX
    rwa [← e512, ← e12] at this
  · intro X hX
    have := region {3, 4} {5, 3, 4} h2 X hX
    rwa [← e534, ← e34] at this
  · intro i hi
    have hi' : 1 ≤ i ∧ i ≤ 4 := by simp only [mem_insert, mem_singleton] at hi; omega
    let k : Fin 6 := ⟨i, by omega⟩
    obtain ⟨hlow, hval⟩ := h4 k hi'.1 hi'.2
    have hk : ({i, 5} : Finset ℕ) = ({k, 5} : Finset (Fin 6)).image Fin.val := by
      simp [k, Finset.image_insert]
    have hcut : cut G {i, 5} = 2 := by
      rw [hk, hbr, ← hcast, hval]; norm_num
    refine ⟨⟨⟨⟨?_, insert_nonempty _ _, ?_⟩, mem_insert_self _ _⟩, fun Y hY => ?_⟩, hcut⟩
    · rw [hk]; exact image_subset_image (subset_univ _)
    · simp only [mem_insert, mem_singleton]; omega
    · obtain ⟨⟨hYV, -, hY0⟩, hYi⟩ := hY
      rw [hcut, himg Y hYV, hbr, ← hcast]
      have hkY : k ∈ (univ.filter fun v : Fin 6 => v.val ∈ Y) := by simpa [k] using hYi
      exact le_trans (by norm_num) (Int.cast_le.mpr (hlow _ (hz Y hYV hY0) hkY))
