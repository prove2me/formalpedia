-- Prove2me | solution 1 for AutobidInapprox.seq_time_sharing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:18:11.868381+00:00
-- url     : https://prove2.me/submissions/fc6b0679-a709-42ff-b8f7-9fe0afdd1330

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq
import Theorems.hex_5b.hex_ac.Thm_AutobidInapprox_seq_concat

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hNR : I.NoReserve) (m₁ m₂ : N → ℝ) (x₁ x₂ : N → S → ℝ)
    (h₁ : I.IsEquilibrium m₁ x₁) (h₂ : I.IsEquilibrium m₂ x₂) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ m x, I.IsSecondPriceSeq (a + b) 0 m x ∧
      I.seqRevenue (a + b) m x = ((a : ℝ) * I.revenue m₁ x₁ + (b : ℝ) * I.revenue m₂ x₂) / (a + b) ∧
      I.seqWelfare (a + b) x = ((a : ℝ) * I.welfare x₁ + (b : ℝ) * I.welfare x₂) / (a + b) := by
  obtain ⟨s₁, r₁, w₁⟩ := equilibrium_constant_seq I hNR m₁ x₁ h₁ a ha 0 le_rfl
  obtain ⟨s₂, r₂, w₂⟩ := equilibrium_constant_seq I hNR m₂ x₂ h₂ b hb 0 le_rfl
  obtain ⟨hs, hr, hw⟩ := seq_concat I a b 0 _ _ _ _ s₁ s₂
  refine ⟨_, _, hs, ?_, ?_⟩
  · rw [hr, r₁, r₂]; push_cast; ring
  · rw [hw, w₁, w₂]; push_cast; ring
