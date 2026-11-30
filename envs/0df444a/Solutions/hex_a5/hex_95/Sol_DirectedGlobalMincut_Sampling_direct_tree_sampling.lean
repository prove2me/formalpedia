-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.direct_tree_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:59:45.194049+00:00
-- url     : https://prove2.me/submissions/751e2059-9913-46b9-9ff1-f363b05ae1a5

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace DTS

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


end DTS

open DTS in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, IsTree G r (U i)) ∧ (∀ e, ∑ i, c i * incidence (U i) e = x e) ∧
      ∀ S, IsRootedCut r S →
        2 - ∑ e ∈ G.enteringArcs S, x e ≤ ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) := by
  unfold arborescencePolytope at hx
  rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, hι, w, z, hw0, hw1, hz, hsum⟩ := hx
  choose V hV hVz using hz
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hJ : ∀ F : ι → ℝ, ∑ j, F (eqv.symm j) = ∑ j, F j := fun F => Equiv.sum_comp eqv.symm F
  have hmarg : ∀ e, ∑ i, w i * incidence (V i) e = x e := by
    intro e
    rw [← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _; rw [hVz i]
  refine ⟨Fintype.card ι, fun j => w (eqv.symm j), fun j => V (eqv.symm j), fun j => hw0 _,
    by rw [hJ w]; exact hw1, fun j => hV _, fun e => ?_, fun S hS => ?_⟩
  · rw [hJ (fun i => w i * incidence (V i) e)]; exact hmarg e
  · rw [hJ (fun i => w i * (if OneRespects G (V i) S then 1 else 0))]
    set X : Finset (Fin m) → ℝ := fun T => ∑ e ∈ G.enteringArcs S, incidence T e with hX
    have hXcard : ∀ T, X T = ((T ∩ G.enteringArcs S).card : ℝ) := by
      intro T; simp only [hX]; unfold incidence
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
    have hEX : ∑ i, w i * X (V i) = ∑ e ∈ G.enteringArcs S, x e := by
      simp only [hX]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun e _ => hmarg e)
    have hpt : ∀ i, 2 - (if OneRespects G (V i) S then (1 : ℝ) else 0) ≤ X (V i) := by
      intro i
      have h1 := tree_enters G r (V i) (hV i) S hS
      rw [hXcard]
      unfold OneRespects
      by_cases h : (V i ∩ G.enteringArcs S).card = 1
      · rw [if_pos h, h]; norm_num
      · rw [if_neg h]
        have : 2 ≤ (V i ∩ G.enteringArcs S).card := by omega
        have : (2 : ℝ) ≤ ((V i ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast this
        linarith
    have hlow : ∑ i, w i * (2 - (if OneRespects G (V i) S then (1 : ℝ) else 0)) ≤
        ∑ i, w i * X (V i) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hw0 i))
    have hsplit : ∑ i, w i * (2 - (if OneRespects G (V i) S then (1 : ℝ) else 0)) =
        2 - ∑ i, w i * (if OneRespects G (V i) S then (1 : ℝ) else 0) := by
      have : ∀ i, w i * (2 - (if OneRespects G (V i) S then (1 : ℝ) else 0)) =
          2 * w i - w i * (if OneRespects G (V i) S then (1 : ℝ) else 0) := fun i => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1]; ring
    linarith
