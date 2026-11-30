-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.tree_crossing_le_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:38.789301+00:00
-- url     : https://prove2.me/submissions/c2227289-3de7-446b-b301-9d5489125c5c

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace TCS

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

lemma crossing_le (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) : (T ∩ G.enteringArcs S).card ≤ S.card := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  apply Finset.card_le_card_of_injOn (fun e => G.head e)
  · intro e he
    have := Finset.mem_inter.1 he
    simp only [Digraph.enteringArcs, Finset.mem_filter] at this
    exact this.2.2.2
  · intro e1 h1 e2 h2 heq
    have h1T := (Finset.mem_inter.1 h1).1
    have h2T := (Finset.mem_inter.1 h2).1
    have hv : G.head e1 ≠ r := by
      have := A.root_inDeg e1 (by rw [hA]; exact h1T); rwa [hr] at this
    obtain ⟨a, _, hu⟩ := A.inDeg_one (G.head e1) (by rw [hV]; exact Finset.mem_univ _)
      (by rw [hr]; exact hv)
    rw [hA] at hu
    exact (hu e1 ⟨h1T, rfl⟩).trans (hu e2 ⟨h2T, heq.symm⟩).symm

end TCS

open TCS in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) :
    (∀ T, IsTree G r T → ∀ S : Finset (Fin n), (T ∩ G.enteringArcs S).card ≤ S.card) ∧
    ∀ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), ∑ i, c i = 1 →
      (∀ i, IsTree G r (U i)) → ∀ S, IsRootedCut r S → S.card = 2 →
        ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) =
          2 - ∑ e ∈ G.enteringArcs S, ∑ i, c i * incidence (U i) e := by
  refine ⟨fun T hT S => crossing_le G r T hT S, fun k c U hc1 hU S hS hS2 => ?_⟩
  have hX : ∀ i, (if OneRespects G (U i) S then (1 : ℝ) else 0) =
      2 - ∑ e ∈ G.enteringArcs S, incidence (U i) e := by
    intro i
    have h1 := tree_enters G r (U i) (hU i) S hS
    have h2 := crossing_le G r (U i) (hU i) S
    have hsum : ∑ e ∈ G.enteringArcs S, incidence (U i) e =
        ((U i ∩ G.enteringArcs S).card : ℝ) := by
      unfold incidence
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
    rw [hsum]
    unfold OneRespects
    by_cases h : (U i ∩ G.enteringArcs S).card = 1
    · rw [if_pos h, h]; norm_num
    · rw [if_neg h]
      have : (U i ∩ G.enteringArcs S).card = 2 := by omega
      rw [this]; norm_num
  simp_rw [hX]
  have e1 : ∑ i, c i * (2 - ∑ e ∈ G.enteringArcs S, incidence (U i) e) =
      ∑ i, 2 * c i - ∑ i, ∑ e ∈ G.enteringArcs S, c i * incidence (U i) e := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.mul_sum]; ring
  rw [e1, Finset.sum_comm, ← Finset.mul_sum, hc1, mul_one]
