-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.direct_tree_sampling_j_respect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:06:32.767048+00:00
-- url     : https://prove2.me/submissions/9eb3a343-4b6f-4a1f-9608-04fe99599ffa

import Mathlib
import Theorems.hex_a5.hex_95.Thm_DirectedGlobalMincut_Sampling_direct_tree_sampling

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace JRS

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


end JRS

open JRS in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧ (∀ e, ∑ i, c i * incidence (U i) e = x e) ∧
      ∀ S, IsRootedCut r S → ∀ j : ℕ, 1 ≤ j →
        (j + 1 : ℝ) - ∑ e ∈ G.enteringArcs S, x e ≤
          j * ∑ i, c i * (if (U i ∩ G.enteringArcs S).card ≤ j then 1 else 0) := by
  obtain ⟨k, c, U, hc0, hc1, hU, hm, -⟩ := direct_tree_sampling G r x hx
  refine ⟨k, c, U, hc0, hc1, hU, hm, fun S hS j hj => ?_⟩
  set X : Finset (Fin m) → ℝ := fun T => ∑ e ∈ G.enteringArcs S, incidence T e with hX
  have hXcard : ∀ T, X T = ((T ∩ G.enteringArcs S).card : ℝ) := by
    intro T; simp only [hX]; unfold incidence
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have hEX : ∑ i, c i * X (U i) = ∑ e ∈ G.enteringArcs S, x e := by
    simp only [hX]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun e _ => hm e)
  have hpt : ∀ i, (j + 1 : ℝ) - j * (if (U i ∩ G.enteringArcs S).card ≤ j then (1 : ℝ) else 0) ≤
      X (U i) := by
    intro i
    have h1 := tree_enters G r (U i) (hU i) S hS
    rw [hXcard]
    by_cases h : (U i ∩ G.enteringArcs S).card ≤ j
    · rw [if_pos h]
      have : (1 : ℝ) ≤ ((U i ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast h1
      linarith
    · rw [if_neg h]
      have : j + 1 ≤ (U i ∩ G.enteringArcs S).card := by omega
      have : (j + 1 : ℝ) ≤ ((U i ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast this
      linarith
  have hlow : ∑ i, c i * ((j + 1 : ℝ) -
      j * (if (U i ∩ G.enteringArcs S).card ≤ j then (1 : ℝ) else 0)) ≤ ∑ i, c i * X (U i) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hc0 i))
  have hsplit : ∑ i, c i * ((j + 1 : ℝ) -
      j * (if (U i ∩ G.enteringArcs S).card ≤ j then (1 : ℝ) else 0)) =
      (j + 1 : ℝ) - j * ∑ i, c i * (if (U i ∩ G.enteringArcs S).card ≤ j then (1 : ℝ) else 0) := by
    have : ∀ i, c i * ((j + 1 : ℝ) - j * (if (U i ∩ G.enteringArcs S).card ≤ j then (1 : ℝ) else 0)) =
        (j + 1 : ℝ) * c i - j * (c i * (if (U i ∩ G.enteringArcs S).card ≤ j then (1 : ℝ) else 0)) :=
      fun i => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1]; ring
  linarith
