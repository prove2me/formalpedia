-- Prove2me | solution 1 for ShapleyFair.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:37:01.914763+00:00
-- url     : https://prove2.me/submissions/e9ba5fb8-dcb9-4af8-900c-fec2a63a88b8

import Theorems.hex_1c.hex_86.Thm_ShapleyFair_corollary_A_2

noncomputable section
open Finset ShapleyFair

theorem solution :
    (∃ c d : ℕ, ∀ n m : ℕ, ∀ ε δ : ℝ, 0 < n → 0 < ε ∧ ε < 1 → 0 < δ ∧ δ < 1 →
      (estimatorCost n (sampleCount n ε δ) : ℝ) ≤
        c * ((n : ℝ) + m + 1 / ε + Real.log (1 / δ) + 1) ^ d) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ I : Instance n m, IsConcaveInstance I → ∀ ε δ : ℝ,
    0 < ε ∧ ε < 1 → 0 < δ ∧ δ < 1 →
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T | ∀ i,
      (1 - ε) * shapleyValue I i ≤ sampleEstimate I ω i ∧
      sampleEstimate I ω i ≤ (1 + ε) * shapleyValue I i} ≥
      1 - δ := by
  classical
  obtain ⟨⟨c, d, hcost⟩, hprob⟩ := corollary_A_2
  refine ⟨⟨c, d, fun n m ε δ hn hε hδ => hcost n m ε δ hn hε.1 hδ⟩, ?_⟩
  intro n m hn I hI ε δ hε hδ
  refine (hprob hn I hI ε δ hε.1 hδ).trans ?_
  unfold uniformProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro ω hω
  simp only [mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
  intro i
  obtain ⟨hl, hu⟩ := hω i
  constructor <;> linarith
