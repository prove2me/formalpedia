-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_valid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:29:11.431056+00:00
-- url     : https://prove2.me/submissions/e2a7b6f0-a386-48b9-b209-6b1a3b321aa3

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace APV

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


lemma tree_indeg (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) (v : Fin n) :
    ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), incidence T e = if v = r then 0 else 1 := by
  have hsum : ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), incidence T e =
      ((T.filter (fun e => G.head e = v)).card : ℝ) := by
    unfold incidence
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext e; simp [and_comm]
  rw [hsum]
  obtain ⟨A, hV, hr, hA⟩ := hT
  split_ifs with hv
  · have : T.filter (fun e => G.head e = v) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro e he
      have := A.root_inDeg e (by rw [hA]; exact he)
      rw [hr, ← hv] at this; exact this
    rw [this]; simp
  · obtain ⟨a, ⟨haA, hav⟩, hu⟩ := A.inDeg_one v (by rw [hV]; exact Finset.mem_univ _) (by rw [hr]; exact hv)
    have : T.filter (fun e => G.head e = v) = {a} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hev⟩; exact hu e ⟨by rw [hA]; exact he, hev⟩
      · rintro rfl; exact ⟨by rw [← hA]; exact haA, hav⟩
    rw [this]; simp

end APV

open APV in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (x : Fin m → ℝ)
    (hx : x ∈ arborescencePolytope G r) :
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ e, e ∉ G.arcs → x e = 0) ∧
    (∀ v, ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), x e = if v = r then 0 else 1) ∧
    ∑ e, x e = (n : ℝ) - 1 ∧
    ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e := by
  set P : Set (Fin m → ℝ) := {y | (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧ (∀ e, e ∉ G.arcs → y e = 0) ∧
    (∀ v, ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), y e = if v = r then 0 else 1) ∧
    ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, y e} with hP
  have hsub : arborescencePolytope G r ⊆ P := by
    unfold arborescencePolytope
    apply convexHull_min
    · rintro y ⟨T, hT, rfl⟩
      refine ⟨fun e => ?_, fun e he => ?_, fun v => tree_indeg G r T hT v, fun S hS => ?_⟩
      · unfold incidence; split_ifs <;> norm_num
      · unfold incidence
        rw [if_neg (fun h => he (tree_subset G r T hT h))]
      · have h1 := tree_enters G r T hT S hS
        have : ∑ e ∈ G.enteringArcs S, incidence T e = ((T ∩ G.enteringArcs S).card : ℝ) := by
          unfold incidence
          rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
        rw [this]; exact_mod_cast h1
    · intro a ha b hb s t hs ht hst
      obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
      obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
      have hlin : ∀ F : Finset (Fin m), ∑ e ∈ F, (s • a + t • b) e =
          s * ∑ e ∈ F, a e + t * ∑ e ∈ F, b e := by
        intro F
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine ⟨fun e => ?_, fun e he => ?_, fun v => ?_, fun S hS => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        obtain ⟨h1, h2⟩ := ha1 e; obtain ⟨h3, h4⟩ := hb1 e
        constructor
        · positivity
        · nlinarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [ha2 e he, hb2 e he]; ring
      · rw [hlin, ha3 v, hb3 v]
        split_ifs <;> linarith
      · rw [hlin]
        have := ha4 S hS; have := hb4 S hS
        nlinarith
  obtain ⟨h1, h2, h3, h4⟩ := hsub hx
  refine ⟨h1, h2, h3, ?_, h4⟩
  have : ∑ e, x e = ∑ v, ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), x e := by
    rw [Finset.sum_fiberwise]
  rw [this]
  simp_rw [h3]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun v : Fin n => ¬ v = r)) = Finset.univ.erase r := by
    ext v; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact r.elim0)
  rw [Nat.cast_sub hn]; simp
