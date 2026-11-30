-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.one_respected_min_cuts_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:32:54.150251+00:00
-- url     : https://prove2.me/submissions/2a279031-5e25-4b66-b82b-e30436d4b465

import Mathlib
import Theorems.hex_b6.hex_83.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_valid

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace OML

variable {n m : ℕ}

theorem submod (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) (A B : Finset (Fin n)) :
    ∑ e ∈ G.enteringArcs (A ∩ B), w e + ∑ e ∈ G.enteringArcs (A ∪ B), w e ≤
      ∑ e ∈ G.enteringArcs A, w e + ∑ e ∈ G.enteringArcs B, w e := by
  simp only [Digraph.enteringArcs, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have := hw a
  by_cases h1 : G.tail a ∈ A <;> by_cases h2 : G.tail a ∈ B <;>
    by_cases h3 : G.head a ∈ A <;> by_cases h4 : G.head a ∈ B <;>
    simp [Finset.mem_inter, Finset.mem_union, h1, h2, h3, h4] <;> linarith

lemma card_eq (T : Finset (Fin m)) (X : Finset (Fin m)) :
    ((T ∩ X).card : ℝ) = ∑ e ∈ X, incidence T e := by
  simp only [incidence]
  rw [Finset.sum_boole]
  congr 2
  ext e; simp [and_comm]

lemma tree_ge (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) : 1 ≤ ∑ e ∈ G.enteringArcs S, incidence T e :=
  (arborescence_polytope_valid G r (incidence T)
    (subset_convexHull ℝ _ ⟨T, hT, rfl⟩)).2.2.2.2 S hS

end OML

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (T : Finset (Fin m)) (hT : IsTree G r T) (S₁ S₂ : Finset (Fin n))
    (h₁ : IsRootedMinimum G w r S₁) (h₂ : IsRootedMinimum G w r S₂)
    (o₁ : OneRespects G T S₁) (o₂ : OneRespects G T S₂) (hne : (S₁ ∩ S₂).Nonempty) :
    IsRootedMinimum G w r (S₁ ∩ S₂) ∧ IsRootedMinimum G w r (S₁ ∪ S₂) ∧
      OneRespects G T (S₁ ∩ S₂) ∧ OneRespects G T (S₁ ∪ S₂) := by
  have hi : IsRootedCut r (S₁ ∩ S₂) := ⟨hne, fun h => h₁.1.2 (Finset.mem_inter.1 h).1⟩
  have hu : IsRootedCut r (S₁ ∪ S₂) := ⟨h₁.1.1.mono Finset.subset_union_left, fun h => by
    rcases Finset.mem_union.1 h with h | h
    · exact h₁.1.2 h
    · exact h₂.1.2 h⟩
  have hsub := OML.submod G w hw S₁ S₂
  have a1 := h₁.2 _ hi
  have a2 := h₁.2 _ hu
  have a3 := h₂.2 _ hi
  have a4 := h₂.2 _ hu
  have a5 := h₁.2 _ h₂.1
  have a6 := h₂.2 _ h₁.1
  simp only [cutWeight] at a1 a2 a3 a4 a5 a6
  have c := OML.submod G (incidence T) (fun e => by unfold incidence; split_ifs <;> norm_num) S₁ S₂
  have g1 := OML.tree_ge G r T hT _ hi
  have g2 := OML.tree_ge G r T hT _ hu
  have e1 : ((T ∩ G.enteringArcs S₁).card : ℝ) = 1 := by exact_mod_cast o₁
  have e2 : ((T ∩ G.enteringArcs S₂).card : ℝ) = 1 := by exact_mod_cast o₂
  rw [OML.card_eq] at e1 e2
  refine ⟨⟨hi, fun U hU => ?_⟩, ⟨hu, fun U hU => ?_⟩, ?_, ?_⟩
  · have := h₁.2 U hU; simp only [cutWeight] at this ⊢; linarith
  · have := h₁.2 U hU; simp only [cutWeight] at this ⊢; linarith
  · unfold OneRespects
    have : ((T ∩ G.enteringArcs (S₁ ∩ S₂)).card : ℝ) = 1 := by rw [OML.card_eq]; linarith
    exact_mod_cast this
  · unfold OneRespects
    have : ((T ∩ G.enteringArcs (S₁ ∪ S₂)).card : ℝ) = 1 := by rw [OML.card_eq]; linarith
    exact_mod_cast this
