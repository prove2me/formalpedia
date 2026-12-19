-- Prove2me | solution 1 for AutobidInapprox.seq_slack_mono
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:15:46.972594+00:00
-- url     : https://prove2.me/submissions/61992849-5f30-48ed-895e-9aed92dd747e

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (β β' : ℝ) (hβ : β ≤ β') (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : I.IsSecondPriceSeq T β m x) :
    I.IsSecondPriceSeq T β' m x ∧
      {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x} ⊆
        {r | ∃ m x, I.IsSecondPriceSeq T β' m x ∧ r = I.seqRevenue T m x} ∧
      {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} ⊆
        {w | ∃ m x, I.IsSecondPriceSeq T β' m x ∧ w = I.seqWelfare T x} := by
  have key : ∀ m x, I.IsSecondPriceSeq T β m x → I.IsSecondPriceSeq T β' m x := by
    rintro m x ⟨hT, hA, hR⟩
    exact ⟨hT, hA, fun i => by have := hR i; linarith⟩
  refine ⟨key m x h, ?_, ?_⟩
  · rintro _ ⟨m, x, h, rfl⟩; exact ⟨m, x, key m x h, rfl⟩
  · rintro _ ⟨m, x, h, rfl⟩; exact ⟨m, x, key m x h, rfl⟩
