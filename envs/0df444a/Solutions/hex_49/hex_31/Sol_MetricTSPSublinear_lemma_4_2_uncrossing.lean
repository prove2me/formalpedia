-- Prove2me | solution 1 for MetricTSPSublinear.lemma_4_2_uncrossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:41.450936+00:00
-- url     : https://prove2.me/submissions/195b3a0e-9f3f-42aa-9aeb-029dedf37577

import Mathlib

open Finset

theorem solution {V : Type} [Fintype V] [DecidableEq V] (y : Finset V → ℝ) (A B : Finset V) (δ : ℝ)
    (hy : ∀ C, 0 ≤ y C) (hδ : 0 < δ) (hδA : δ ≤ y A) (hδB : δ ≤ y B)
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) (hint : (A ∩ B).Nonempty) :
    let y₂ : Finset V → ℝ := fun C => y C - (if C = A then δ else 0) - (if C = B then δ else 0) +
      (if C = A ∪ B then δ else 0) + (if C = A ∩ B then δ else 0)
    (∀ C, 0 ≤ y₂ C) ∧ ∑ C, y₂ C = ∑ C, y C ∧
    (∀ u v, ∑ C, (if (u ∈ C) ≠ (v ∈ C) then y₂ C else 0) ≤ ∑ C, (if (u ∈ C) ≠ (v ∈ C) then y C else 0)) ∧
    ∑ C, y₂ C * ((C.card : ℝ) * (Fintype.card V - C.card)) <
      ∑ C, y C * ((C.card : ℝ) * (Fintype.card V - C.card)) := by
  intro y₂
  classical
  -- the four sets are distinct
  have hAuB_A : A ∪ B ≠ A := fun h => hBA (h ▸ subset_union_right)
  have hAuB_B : A ∪ B ≠ B := fun h => hAB (h ▸ subset_union_left)
  have hAiB_A : A ∩ B ≠ A := fun h => hAB (h ▸ inter_subset_right)
  have hAiB_B : A ∩ B ≠ B := fun h => hBA (h ▸ inter_subset_left)
  have hA_B : A ≠ B := fun h => hAB (h ▸ subset_refl A)
  have hAuB_AiB : A ∪ B ≠ A ∩ B := by
    intro h; apply hAB; intro x hx
    have : x ∈ A ∩ B := h ▸ mem_union_left B hx
    exact (mem_inter.mp this).2
  -- generic sum of the perturbation against any weight
  have hpert : ∀ g : Finset V → ℝ, ∑ C, y₂ C * g C =
      ∑ C, y C * g C + δ * (g (A ∪ B) + g (A ∩ B) - g A - g B) := by
    intro g
    simp only [y₂, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C
    simp only [y₂]
    by_cases h1 : C = A
    · subst h1; simp [hA_B, hAuB_A.symm, hAiB_A.symm]; linarith [hy C]
    by_cases h2 : C = B
    · subst h2; simp [h1, hAuB_B.symm, hAiB_B.symm]; linarith [hy C]
    simp only [h1, h2, if_false]
    split_ifs <;> linarith [hy C]
  · have := hpert (fun _ => 1); simpa using this
  · intro u v
    have h1 := hpert (fun C => if (u ∈ C) ≠ (v ∈ C) then 1 else 0)
    have e1 : ∀ z : Finset V → ℝ, ∑ C, (if (u ∈ C) ≠ (v ∈ C) then z C else 0) =
        ∑ C, z C * (if (u ∈ C) ≠ (v ∈ C) then 1 else 0) := by
      intro z; apply sum_congr rfl; intro C _; split_ifs <;> ring
    rw [e1, e1, h1]
    have key : ((if (u ∈ A ∪ B) ≠ (v ∈ A ∪ B) then (1:ℝ) else 0) +
        (if (u ∈ A ∩ B) ≠ (v ∈ A ∩ B) then 1 else 0) -
        (if (u ∈ A) ≠ (v ∈ A) then 1 else 0) - (if (u ∈ B) ≠ (v ∈ B) then 1 else 0)) ≤ 0 := by
      simp only [mem_union, mem_inter]
      by_cases a1 : u ∈ A <;> by_cases a2 : u ∈ B <;> by_cases a3 : v ∈ A <;> by_cases a4 : v ∈ B <;>
        simp [a1, a2, a3, a4]
    nlinarith
  · have h1 := hpert (fun C => (C.card : ℝ) * (Fintype.card V - C.card))
    rw [h1]
    have hcu : ((A ∪ B).card : ℝ) = A.card + B.card - (A ∩ B).card := by
      have := card_union_add_card_inter A B
      have : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast this
      linarith
    have ha : ((A ∩ B).card : ℝ) < A.card := by
      exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, hAiB_A⟩)
    have hb : ((A ∩ B).card : ℝ) < B.card := by
      exact_mod_cast card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right, hAiB_B⟩)
    have hdiff : ((A ∪ B).card : ℝ) * (Fintype.card V - (A ∪ B).card) +
        ((A ∩ B).card : ℝ) * (Fintype.card V - (A ∩ B).card) -
        (A.card : ℝ) * (Fintype.card V - A.card) - (B.card : ℝ) * (Fintype.card V - B.card)
        = -2 * ((A.card : ℝ) - (A ∩ B).card) * ((B.card : ℝ) - (A ∩ B).card) := by
      rw [hcu]; ring
    have hneg : δ * (((A ∪ B).card : ℝ) * (Fintype.card V - (A ∪ B).card) +
        ((A ∩ B).card : ℝ) * (Fintype.card V - (A ∩ B).card) -
        (A.card : ℝ) * (Fintype.card V - A.card) - (B.card : ℝ) * (Fintype.card V - B.card)) < 0 := by
      rw [hdiff]
      have : 0 < ((A.card : ℝ) - (A ∩ B).card) * ((B.card : ℝ) - (A ∩ B).card) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    linarith
