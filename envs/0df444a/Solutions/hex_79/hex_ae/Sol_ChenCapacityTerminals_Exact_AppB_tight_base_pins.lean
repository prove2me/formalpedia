-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.tight_base_pins
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:18:39.948466+00:00
-- url     : https://prove2.me/submissions/aa1248aa-f6a5-4f9a-91a1-36ecad35336f

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact Finset

theorem solution (G : Network) (hG : G.Valid) (X : Finset ℕ) (L : ℝ) (hcut : cut G X ≤ L) :
    -- if a family T of arc records entering X already pays L, the cut equals L and every other
    -- arc of positive capacity with head in X has its tail in X ...
    (∀ T : Finset Arc, (∀ a ∈ T, a ∈ G.arcs ∧ a.tail ∉ X ∧ a.head ∈ X) →
      L ≤ ∑ a ∈ T, a.capacity →
      cut G X = L ∧ ∀ e ∈ G.arcs, e ∉ T → 0 < e.capacity → e.head ∈ X → e.tail ∈ X) ∧
    -- ... in particular, with all k seeds in X, every q outside X and L = 2k, the k base arcs
    -- q → x of capacity two pin the tail of every other positive arc into X
    (∀ (k : ℕ) (x q : ℕ → ℕ), Set.InjOn x (range k) → L = 2 * k →
      (∀ c < k, x c ∈ X ∧ q c ∉ X ∧ (⟨q c, x c, 2⟩ : Arc) ∈ G.arcs) →
      ∀ e ∈ G.arcs, (∀ c < k, e ≠ ⟨q c, x c, 2⟩) → 0 < e.capacity → e.head ∈ X → e.tail ∈ X) := by
  classical
  set f : Arc → ℝ := fun e => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0
    with hf
  have fnn : ∀ a ∈ G.arcs, 0 ≤ f a := by
    intro a ha; simp only [f]; split_ifs
    · exact (hG a ha).2.2
    · exact le_refl 0
  have key : ∀ T : Finset Arc, (∀ a ∈ T, a ∈ G.arcs ∧ a.tail ∉ X ∧ a.head ∈ X) →
      ∑ a ∈ T, a.capacity ≤ cut G X := by
    intro T hT
    have h1 : ∑ a ∈ T, a.capacity = ∑ a ∈ T, f a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      obtain ⟨ham, ht, hh⟩ := hT a ha
      have hc : a.tail ∈ G.vertices \ X ∧ a.head ∈ X := ⟨Finset.mem_sdiff.mpr ⟨(hG a ham).1, ht⟩, hh⟩
      simp only [f, if_pos hc]
    have h2 : ∑ a ∈ T, f a ≤ ∑ a ∈ G.arcs.toFinset, f a :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => List.mem_toFinset.mpr (hT a ha).1)
        (fun a ha _ => fnn a (List.mem_toFinset.mp ha))
    have h3 : ∑ a ∈ G.arcs.toFinset, f a ≤ (G.arcs.map f).sum := by
      rw [Finset.sum_eq_multiset_sum, List.toFinset_val, Multiset.map_coe, Multiset.sum_coe]
      exact ((List.dedup_sublist _).map f).sum_le_sum
        (fun y hy => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy; exact fnn a ha)
    have : cut G X = (G.arcs.map f).sum := rfl
    linarith
  have general : ∀ T : Finset Arc, (∀ a ∈ T, a ∈ G.arcs ∧ a.tail ∉ X ∧ a.head ∈ X) →
      L ≤ ∑ a ∈ T, a.capacity →
      cut G X = L ∧ ∀ e ∈ G.arcs, e ∉ T → 0 < e.capacity → e.head ∈ X → e.tail ∈ X := by
    intro T hT hTL
    refine ⟨le_antisymm hcut (le_trans hTL (key T hT)), ?_⟩
    intro e he heT hpos hh
    by_contra ht
    have hT' : ∀ a ∈ insert e T, a ∈ G.arcs ∧ a.tail ∉ X ∧ a.head ∈ X := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨he, ht, hh⟩
      · exact hT a ha
    have := key _ hT'
    rw [sum_insert heT] at this
    linarith
  refine ⟨general, ?_⟩
  intro k x q hx hL hbase e he hne hpos hh
  let T : Finset Arc := (range k).image fun c => (⟨q c, x c, 2⟩ : Arc)
  have hT : ∀ a ∈ T, a ∈ G.arcs ∧ a.tail ∉ X ∧ a.head ∈ X := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    obtain ⟨h1, h2, h3⟩ := hbase c (mem_range.mp hc)
    exact ⟨h3, h2, h1⟩
  have hsum : ∑ a ∈ T, a.capacity = 2 * k := by
    rw [sum_image]
    · simp [mul_comm]
    · intro c hc c' hc' h
      simp only [Arc.mk.injEq] at h
      exact hx hc hc' h.2.1
  have heT : e ∉ T := by
    intro h
    obtain ⟨c, hc, rfl⟩ := mem_image.mp h
    exact hne c (mem_range.mp hc) rfl
  exact (general T hT (by rw [hsum, hL])).2 e he heT hpos hh
