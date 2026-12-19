-- Prove2me | solution 1 for AdDataSharing.Base.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:48:49.319395+00:00
-- url     : https://prove2.me/submissions/6ccb53c1-6534-416f-b7bc-d0773640b4d7

import Mathlib
import Definitions.hex_ad.hex_78.Def_AdDataSharing_Base_Model

open AdDataSharing.Base in
theorem solution (P : Params) (hP : P.Standing) :
    ∃ σ : Plan × Plan, IsSPE P true σ := by
  set s := decide ((1 - P.α) * P.w ≤ P.α * P.C) with hsdef
  -- payoffs as functions of the exchanges (snipe fixed to s)
  set L := payoffOpen P ⟨.adx2, s⟩ ⟨.adx1, s⟩ with hL
  have Lt : ∀ r : Plan, r.ex = .adx1 → payoffOpen P ⟨.adx2, true⟩ r =
      P.α * P.M + (1 - P.α) * P.C - 2 * (1 - P.α) * P.w + P.η₁ * (P.C - P.w) := by
    intro r hr; simp [payoffOpen, hr]
  have Lf : ∀ r : Plan, r.ex = .adx1 → payoffOpen P ⟨.adx2, false⟩ r =
      P.α * P.M + (1 - 2 * P.α) * P.C - (1 - P.α) * P.w + P.η₁ * (P.C - P.w) := by
    intro r hr; simp [payoffOpen, hr]
  have hSO : ∀ e, SnipeOptimal P ⟨e, s⟩ := by
    intro e r hr
    by_cases h : (1 - P.α) * P.w ≤ P.α * P.C
    · have : s = true := by rw [hsdef]; simp [h]
      rw [this]; simp only [Bool.not_true]; rw [Lt r hr, Lf r hr]; nlinarith
    · have : s = false := by rw [hsdef]; simp [h]
      rw [this]; simp only [Bool.not_false]; rw [Lt r hr, Lf r hr]; nlinarith
  -- payoff only depends on the exchanges and the snipe flags (all equal to s)
  set A := payoffOpen P ⟨.adx1, s⟩ ⟨.adx1, s⟩
  set B := payoffOpen P ⟨.adx1, s⟩ ⟨.adx2, s⟩
  set D := payoffOpen P ⟨.adx2, s⟩ ⟨.adx2, s⟩
  have key : ∀ e₁ e₂ : Exchange,
      (∀ e, payoff P true ⟨e, s⟩ ⟨e₂, s⟩ ≤ payoff P true ⟨e₁, s⟩ ⟨e₂, s⟩) →
      (∀ e, payoff P true ⟨e, s⟩ ⟨e₁, s⟩ ≤ payoff P true ⟨e₂, s⟩ ⟨e₁, s⟩) →
      ∃ σ : Plan × Plan, IsSPE P true σ :=
    fun e₁ e₂ h1 h2 => ⟨(⟨e₁, s⟩, ⟨e₂, s⟩), fun _ => ⟨hSO e₁, hSO e₂⟩, h1, h2⟩
  simp only [payoff, if_true] at key
  by_cases hA : L ≤ A
  · apply key .adx1 .adx1 <;> intro e <;> cases e <;> first | exact le_rfl | exact hA
  by_cases hD : B ≤ D
  · apply key .adx2 .adx2 <;> intro e <;> cases e <;> first | exact le_rfl | exact hD
  · apply key .adx1 .adx2
    · intro e; cases e
      · exact le_rfl
      · exact (not_le.mp hD).le
    · intro e; cases e
      · exact (not_le.mp hA).le
      · exact le_rfl
