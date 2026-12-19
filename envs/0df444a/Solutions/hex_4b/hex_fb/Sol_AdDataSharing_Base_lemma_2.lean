-- Prove2me | solution 1 for AdDataSharing.Base.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:48:50.198341+00:00
-- url     : https://prove2.me/submissions/b52b7fff-a861-47b0-89de-ddbe00bad1fe

import Mathlib
import Definitions.hex_ad.hex_78.Def_AdDataSharing_Base_Model

open AdDataSharing.Base in
theorem solution (P : Params) (hP : P.Standing) :
    (∃ σ : Plan × Plan, IsSPE P true σ ∧ σ.1.ex = .adx1 ∧ σ.2.ex = .adx1) ↔
      NoLeave P ∧ NoLeaveSnipe P := by
  have Lt : ∀ r : Plan, r.ex = .adx1 → payoffOpen P ⟨.adx2, true⟩ r =
      P.α * P.M + (1 - P.α) * P.C - 2 * (1 - P.α) * P.w + P.η₁ * (P.C - P.w) := by
    intro r hr; simp [payoffOpen, hr]
  have Lf : ∀ r : Plan, r.ex = .adx1 → payoffOpen P ⟨.adx2, false⟩ r =
      P.α * P.M + (1 - 2 * P.α) * P.C - (1 - P.α) * P.w + P.η₁ * (P.C - P.w) := by
    intro r hr; simp [payoffOpen, hr]
  have AA : ∀ p r : Plan, p.ex = .adx1 → r.ex = .adx1 → payoffOpen P p r = (1 + P.η₂) * (P.C - P.w) := by
    intro p r hp hr; simp [payoffOpen, hp, hr]
  constructor
  · rintro ⟨⟨p, r⟩, ⟨hsn, h1, h2⟩, hp, hr⟩
    simp only at hp hr hsn h1
    have hs := (hsn trivial).1 r hr
    have hd := h1 .adx2
    simp only [payoff, if_true] at hd
    rw [AA p r hp hr] at hd
    unfold NoLeave NoLeaveSnipe
    obtain ⟨pe, ps⟩ := p
    cases ps
    · simp only [Bool.not_false] at hs hd
      rw [Lt r hr, Lf r hr] at hs; rw [Lf r hr] at hd
      constructor <;> nlinarith
    · simp only [Bool.not_true] at hs hd
      rw [Lt r hr, Lf r hr] at hs; rw [Lt r hr] at hd
      constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    unfold NoLeave at h1; unfold NoLeaveSnipe at h2
    set s := decide ((1 - P.α) * P.w ≤ P.α * P.C) with hsdef
    have hSO : SnipeOptimal P ⟨.adx1, s⟩ := by
      intro r hr
      by_cases h : (1 - P.α) * P.w ≤ P.α * P.C
      · have : s = true := by rw [hsdef]; simp [h]
        rw [this]; simp only [Bool.not_true]; rw [Lt r hr, Lf r hr]; nlinarith
      · have : s = false := by rw [hsdef]; simp [h]
        rw [this]; simp only [Bool.not_false]; rw [Lt r hr, Lf r hr]; nlinarith
    have hdev : ∀ e : Exchange, payoff P true ⟨e, s⟩ ⟨.adx1, s⟩ ≤ payoff P true ⟨.adx1, s⟩ ⟨.adx1, s⟩ := by
      intro e; cases e
      · exact le_rfl
      · simp only [payoff, if_true]
        rw [AA ⟨.adx1, s⟩ ⟨.adx1, s⟩ rfl rfl]
        by_cases h : (1 - P.α) * P.w ≤ P.α * P.C
        · have : s = true := by rw [hsdef]; simp [h]
          rw [this, Lt _ rfl]; nlinarith
        · have : s = false := by rw [hsdef]; simp [h]
          rw [this, Lf _ rfl]; nlinarith
    exact ⟨(⟨.adx1, s⟩, ⟨.adx1, s⟩), ⟨fun _ => ⟨hSO, hSO⟩, hdev, hdev⟩, rfl, rfl⟩
