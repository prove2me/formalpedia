-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.mixture_one_respects_near_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:13:21.818785+00:00
-- url     : https://prove2.me/submissions/e18a2295-5422-4e6a-b5fa-e982625824b7

import Mathlib
import Theorems.hex_bb.hex_3b.Thm_DirectedGlobalMincut_Sampling_marginal_contraction_iterate_exists

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace MOR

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

lemma tree_card_le (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T.card ≤ n - 1 := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have h1 : T.card ≤ (Finset.univ.erase r).card := by
    apply Finset.card_le_card_of_injOn (fun e => G.head e)
    · intro e he
      have := A.root_inDeg e (by rw [hA]; exact he)
      rw [hr] at this
      simp [this]
    · intro e1 h1 e2 h2 heq
      have hv : G.head e1 ≠ r := by
        have := A.root_inDeg e1 (by rw [hA]; exact h1); rwa [hr] at this
      obtain ⟨a, _, hu⟩ := A.inDeg_one (G.head e1) (by rw [hV]; exact Finset.mem_univ _)
        (by rw [hr]; exact hv)
      rw [hA] at hu
      exact (hu e1 ⟨h1, rfl⟩).trans (hu e2 ⟨h2, heq.symm⟩).symm
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  exact h1


lemma polytope_nonneg (G : Graph n m) (r : Fin n) (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) :
    ∀ e, 0 ≤ x e := by
  have hsub : arborescencePolytope G r ⊆ {y : Fin m → ℝ | ∀ e, 0 ≤ y e} := by
    unfold arborescencePolytope
    apply convexHull_min
    · rintro y ⟨R, _, rfl⟩ e; unfold incidence; split_ifs <;> norm_num
    · intro a ha b hb s t hs ht _ e
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
      exact add_nonneg (mul_nonneg hs (ha e)) (mul_nonneg ht (hb e))
  exact hsub hx

end MOR

open MOR in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T₀ : Finset (Fin m))
    (hT₀ : IsTree G r T₀) (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) (t : ℕ)
    (ht : 16 * n ≤ 2 ^ t) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧
      ∀ S, IsRootedCut r S → ∑ e ∈ G.enteringArcs S, x e < 4 / 3 →
        1 / 2 < ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) := by
  obtain ⟨k, c, U, hc0, hc1, hU, hm⟩ :=
    marginal_contraction_iterate_exists G r T₀ hT₀ x hx t
  refine ⟨k, c, U, hc0, hc1, hU, fun S hS hxS => ?_⟩
  have hx0 := polytope_nonneg G r x hx
  set X : Finset (Fin m) → ℝ := fun T => ∑ e ∈ G.enteringArcs S, incidence T e with hX
  have hXcard : ∀ T, X T = ((T ∩ G.enteringArcs S).card : ℝ) := by
    intro T; simp only [hX]; unfold incidence
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have hEX : ∑ i, c i * X (U i) = (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, x e +
      (2 : ℝ)⁻¹ ^ t * X T₀ := by
    simp only [hX]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => hm e)
  have hc0' : (0 : ℝ) < (2 : ℝ)⁻¹ ^ t := by positivity
  have hX0 : X T₀ ≤ (n : ℝ) - 1 := by
    rw [hXcard]
    have h1 := Finset.card_le_card (Finset.inter_subset_left : T₀ ∩ G.enteringArcs S ⊆ T₀)
    have h2 := tree_card_le G r T₀ hT₀
    have hn : 1 ≤ n := by
      obtain ⟨⟨v, _⟩, _⟩ := hS; exact Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact v.elim0)
    have : ((T₀ ∩ G.enteringArcs S).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    rw [Nat.cast_sub hn] at this; simpa using this
  have h2t : (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) < 1 / 16 := by
    have : (16 * n : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast ht
    rw [inv_pow]
    have hpos : (0 : ℝ) < 2 ^ t := by positivity
    rw [inv_mul_lt_iff₀ hpos]; nlinarith
  have hsx : 0 ≤ ∑ e ∈ G.enteringArcs S, x e := Finset.sum_nonneg (fun e _ => hx0 e)
  have hfirst : (1 - (2 : ℝ)⁻¹ ^ t) * ∑ e ∈ G.enteringArcs S, x e ≤ ∑ e ∈ G.enteringArcs S, x e := by
    nlinarith
  have hlt : ∑ i, c i * X (U i) < 3 / 2 := by
    have := mul_le_mul_of_nonneg_left hX0 hc0'.le
    linarith
  have hpt : ∀ i, 2 - (if OneRespects G (U i) S then (1 : ℝ) else 0) ≤ X (U i) := by
    intro i
    have h1 := tree_enters G r (U i) (hU i) S hS
    rw [hXcard]
    unfold OneRespects
    by_cases h : (U i ∩ G.enteringArcs S).card = 1
    · rw [if_pos h, h]; norm_num
    · rw [if_neg h]
      have : 2 ≤ (U i ∩ G.enteringArcs S).card := by omega
      have : (2 : ℝ) ≤ ((U i ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast this
      linarith
  have hlow : ∑ i, c i * (2 - (if OneRespects G (U i) S then (1 : ℝ) else 0)) ≤
      ∑ i, c i * X (U i) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hc0 i))
  have hsplit : ∑ i, c i * (2 - (if OneRespects G (U i) S then (1 : ℝ) else 0)) =
      2 - ∑ i, c i * (if OneRespects G (U i) S then (1 : ℝ) else 0) := by
    have : ∀ i, c i * (2 - (if OneRespects G (U i) S then (1 : ℝ) else 0)) =
        2 * c i - c i * (if OneRespects G (U i) S then (1 : ℝ) else 0) := fun i => by ring
    simp_rw [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc1]; ring
  linarith
