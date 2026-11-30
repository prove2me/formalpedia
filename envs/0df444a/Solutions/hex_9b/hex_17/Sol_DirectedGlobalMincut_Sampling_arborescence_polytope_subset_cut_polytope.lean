-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_polytope_subset_cut_polytope
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:16.567545+00:00
-- url     : https://prove2.me/submissions/a02cf383-bfc5-4f68-a46d-d9a1bbd58cf6

import Mathlib
import Theorems.hex_65.hex_6f.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_iff

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace APS

variable {n m : ℕ}

def Rel (G : Graph n m) (T : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ a ∈ T, G.tail a = x ∧ G.head a = y

lemma tree_enters (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) : 1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨A, hv, hr, ha⟩ := hT
  subst hr ha
  obtain ⟨⟨v, hvS⟩, hrS⟩ := hS
  have key : ∀ w, Relation.ReflTransGen (Rel G A.arcs) A.root w → w ∈ S →
      ∃ a ∈ A.arcs, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro w hw
    induction hw with
    | refl => intro h; exact absurd h hrS
    | @tail s t _ hst ih =>
      intro ht
      obtain ⟨a, ha, has, hat⟩ := hst
      by_cases hs : s ∈ S
      · exact ih hs
      · exact ⟨a, ha, has ▸ hs, hat ▸ ht⟩
  obtain ⟨a, ha, h1, h2⟩ := key v (A.reach v (by simp [hv])) hvS
  apply Finset.card_pos.2
  refine ⟨a, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
  simp only [Digraph.enteringArcs, Finset.mem_filter]
  exact ⟨A.arcs_subset ha, h1, h2⟩

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) :
    (∀ e, 0 ≤ x e) ∧ ∑ e, x e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + x e) S := by
  obtain ⟨h0, hdeg, hcut⟩ := (arborescence_polytope_iff G r x).1 hx
  refine ⟨h0, ?_, ?_⟩
  · rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := G.head)
      (fun _ _ => Finset.mem_univ _)]
    simp_rw [hdeg]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.univ.filter (fun v : Fin n => ¬ v = r)) = Finset.univ.erase r := by
      ext v; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Fin.pos r), Nat.cast_one]
  · intro S hS
    have h1 := hcut S hS
    have h2 := tree_enters G r T hT S hS
    simp only [cutWeight, incidence]
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    have e1 : (Finset.filter (fun e => e ∈ T) (G.enteringArcs S)) = T ∩ G.enteringArcs S := by
      ext e; simp [and_comm]
    rw [e1]
    have : (1 : ℝ) ≤ ((T ∩ G.enteringArcs S).card : ℝ) := by exact_mod_cast h2
    linarith

end APS

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (x : Fin m → ℝ) (hx : x ∈ arborescencePolytope G r) :
    (∀ e, 0 ≤ x e) ∧ ∑ e, x e = (n : ℝ) - 1 ∧
      ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + x e) S :=
  APS.main G r T hT x hx
