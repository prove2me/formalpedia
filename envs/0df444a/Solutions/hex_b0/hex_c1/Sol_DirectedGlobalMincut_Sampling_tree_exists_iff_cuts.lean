-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.tree_exists_iff_cuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:33:28.842003+00:00
-- url     : https://prove2.me/submissions/499d18ef-3f87-4fb9-8250-b62391bd1ecc

import Mathlib
import Theorems.hex_5a.hex_89.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace TEX

variable {n m : ℕ}

lemma tree_reach (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) (v : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r v := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have := A.reach v (by rw [hV]; exact Finset.mem_univ _)
  rw [hr, hA] at this; exact this

lemma tree_subset (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T ⊆ G.arcs := by
  obtain ⟨A, _, _, hA⟩ := hT; rw [← hA]; exact A.arcs_subset

lemma tree_enters (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) : 1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hS
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hr
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · exact ih hy
      · exact ⟨a, ha, h1 ▸ hy, h2 ▸ hz⟩
  obtain ⟨a, ha, h1, h2⟩ := key v (tree_reach G r T hT v) hv
  apply Finset.card_pos.2
  refine ⟨a, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
  simp only [Digraph.enteringArcs, Finset.mem_filter]
  exact ⟨tree_subset G r T hT ha, h1, h2⟩

end TEX

open TEX in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) :
    (∃ T, IsTree G r T) ↔ ∀ S, IsRootedCut r S → 1 ≤ (G.enteringArcs S).card := by
  constructor
  · rintro ⟨T, hT⟩ S hS
    exact (tree_enters G r T hT S hS).trans (Finset.card_le_card Finset.inter_subset_right)
  · intro h
    let w : Fin m → ℕ := fun e => if e ∈ G.arcs then 1 else 0
    have hcut : ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, w e := by
      intro S hS
      have hw : ∑ e ∈ G.enteringArcs S, w e = (G.enteringArcs S).card := by
        rw [Finset.card_eq_sum_ones]
        apply Finset.sum_congr rfl; intro e he
        have : e ∈ G.arcs := (Finset.mem_filter.1 he).1
        simp [w, this]
      rw [hw]; exact h S hS
    obtain ⟨x, hx, -⟩ := edmonds_dominated_point G r w 1 le_rfl hcut
    unfold arborescencePolytope at hx
    have hne : ({x | ∃ T, IsTree G r T ∧ x = incidence T} : Set (Fin m → ℝ)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, convexHull_empty] at hx
      exact hx
    obtain ⟨y, T, hT, -⟩ := hne
    exact ⟨T, hT⟩
