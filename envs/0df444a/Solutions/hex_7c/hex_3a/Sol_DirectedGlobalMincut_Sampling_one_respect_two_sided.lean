-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respect_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:50:26.080648+00:00
-- url     : https://prove2.me/submissions/7a71448d-462d-407c-a415-0906c19bcf6a

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace OUB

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

end OUB

open OUB in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (k : ℕ) (c : Fin k → ℝ)
    (U : Fin k → Finset (Fin m)) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    (hU : ∀ i, IsTree G r (U i)) (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    2 - ∑ e ∈ G.enteringArcs S, ∑ i, c i * incidence (U i) e ≤
      ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) ∧
    ((S.card : ℝ) - 1) * ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) ≤
      S.card - ∑ e ∈ G.enteringArcs S, ∑ i, c i * incidence (U i) e := by
  set X : Fin k → ℝ := fun i => ((U i ∩ G.enteringArcs S).card : ℝ) with hX
  have hsum : ∀ i, ∑ e ∈ G.enteringArcs S, incidence (U i) e = X i := by
    intro i; simp only [hX]; unfold incidence
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have hE : ∑ e ∈ G.enteringArcs S, ∑ i, c i * incidence (U i) e = ∑ i, c i * X i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.mul_sum, hsum]
  rw [hE]
  set P : Fin k → ℝ := fun i => if OneRespects G (U i) S then 1 else 0 with hP
  have hlow : ∀ i, 2 - P i ≤ X i := by
    intro i
    have h1 := tree_enters G r (U i) (hU i) S hS
    simp only [hP, hX]; unfold OneRespects
    by_cases h : (U i ∩ G.enteringArcs S).card = 1
    · rw [if_pos h, h]; norm_num
    · rw [if_neg h]
      have : 2 ≤ (U i ∩ G.enteringArcs S).card := by omega
      have : (2 : ℝ) ≤ ((U i ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast this
      linarith
  have hup : ∀ i, X i ≤ S.card - (S.card - 1) * P i := by
    intro i
    have h2 := crossing_le G r (U i) (hU i) S
    simp only [hP, hX]; unfold OneRespects
    by_cases h : (U i ∩ G.enteringArcs S).card = 1
    · rw [if_pos h, h]; norm_num
    · rw [if_neg h]
      have : ((U i ∩ G.enteringArcs S).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
      linarith
  have hlin : ∀ (a b : ℝ), ∑ i, c i * (a - b * P i) = a - b * ∑ i, c i * P i := by
    intro a b
    have : ∀ i, c i * (a - b * P i) = a * c i - b * (c i * P i) := fun i => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1]; ring
  constructor
  · have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hlow i) (hc0 i))
    have h2 := hlin 2 1
    simp only [one_mul] at h2
    linarith
  · have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hup i) (hc0 i))
    rw [hlin] at this
    linarith
