-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.fractional_arborescence_packing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:03:29.35317+00:00
-- url     : https://prove2.me/submissions/9080ca1e-0102-4f1f-a2e0-39e199c1d016

import Mathlib
import Theorems.hex_e0.hex_60.Thm_DirectedGlobalMincut_Sampling_edmonds_dominated_point_real

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace FAP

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

end FAP

open FAP in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∀ lam : ℝ, 0 < lam → (∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e) →
      ∃ (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ y i) ∧ ∑ i, y i = lam ∧
        (∀ i, IsTree G r (U i)) ∧ ∀ e, ∑ i, y i * incidence (U i) e ≤ w e) ∧
    (∀ (k : ℕ) (y : Fin k → ℝ) (U : Fin k → Finset (Fin m)), (∀ i, 0 ≤ y i) →
      (∀ i, IsTree G r (U i)) → (∀ e, ∑ i, y i * incidence (U i) e ≤ w e) →
      ∀ S, IsRootedCut r S → ∑ i, y i ≤ ∑ e ∈ G.enteringArcs S, w e) := by
  constructor
  · intro lam hlam hcut
    obtain ⟨x, hx, hxw⟩ := edmonds_dominated_point_real G r w hw lam hlam hcut
    unfold arborescencePolytope at hx
    rw [mem_convexHull_iff_exists_fintype] at hx
    obtain ⟨ι, hι, c, z, hc0, hc1, hz, hsum⟩ := hx
    choose V hV hVz using hz
    let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have hJ : ∀ F : ι → ℝ, ∑ j, F (eqv.symm j) = ∑ j, F j := fun F => Equiv.sum_comp eqv.symm F
    refine ⟨Fintype.card ι, fun j => lam * c (eqv.symm j), fun j => V (eqv.symm j),
      fun j => mul_nonneg hlam.le (hc0 _), ?_, fun j => hV _, fun e => ?_⟩
    · rw [hJ (fun i => lam * c i), ← Finset.mul_sum, hc1, mul_one]
    · rw [hJ (fun i => lam * c i * incidence (V i) e)]
      have hm : ∑ i, c i * incidence (V i) e = x e := by
        rw [← hsum]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl; intro i _; rw [hVz i]
      have : ∑ i, lam * c i * incidence (V i) e = lam * x e := by
        rw [← hm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [this]
      have := hxw e
      rw [le_div_iff₀ hlam] at this
      linarith
  · intro k y U hy0 hU hyw S hS
    have hX : ∀ i, (1 : ℝ) ≤ ∑ e ∈ G.enteringArcs S, incidence (U i) e := by
      intro i
      have h1 := tree_enters G r (U i) (hU i) S hS
      have : ∑ e ∈ G.enteringArcs S, incidence (U i) e = ((U i ∩ G.enteringArcs S).card : ℝ) := by
        unfold incidence
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
      rw [this]; exact_mod_cast h1
    calc ∑ i, y i ≤ ∑ i, y i * ∑ e ∈ G.enteringArcs S, incidence (U i) e :=
          Finset.sum_le_sum (fun i _ => by have := mul_le_mul_of_nonneg_left (hX i) (hy0 i); linarith)
      _ = ∑ e ∈ G.enteringArcs S, ∑ i, y i * incidence (U i) e := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ e ∈ G.enteringArcs S, w e := Finset.sum_le_sum (fun e _ => hyw e)
