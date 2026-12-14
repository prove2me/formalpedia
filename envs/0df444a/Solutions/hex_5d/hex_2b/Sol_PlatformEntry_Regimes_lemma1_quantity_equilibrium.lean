-- Prove2me | solution 1 for PlatformEntry.Regimes.lemma1_quantity_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:49.401064+00:00
-- url     : https://prove2.me/submissions/6bd21cea-18f1-4850-ad87-ae697ed0529a

import Mathlib
import Definitions.hex_1c.hex_ab.Def_PlatformEntry_Regimes_Model

open PlatformEntry.Regimes

private lemma quadratic_response (c q : ℝ) (hq : 0 ≤ q) :
    (∀ y : {x : ℝ // 0 ≤ x}, y.val * (c - y.val) ≤ q * (c - q)) ↔
      q = max (c / 2) 0 := by
  rcases le_total 0 (c / 2) with hc | hc
  · rw [max_eq_left hc]
    constructor
    · intro h
      have hv : c / 2 * (c - c / 2) ≤ q * (c - q) := h ⟨c / 2, hc⟩
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      exact le_antisymm (by linarith only [hv]) (sq_nonneg _)
    · rintro rfl y
      linarith only [sq_nonneg (y.val - c / 2)]
  · rw [max_eq_right hc]
    constructor
    · intro h
      have hz : (0 : ℝ) * (c - 0) ≤ q * (c - q) := h ⟨0, le_rfl⟩
      rw [zero_mul] at hz
      by_contra hne
      have hp := lt_of_le_of_ne hq (Ne.symm hne)
      exact (mul_neg_of_pos_of_neg hp (show c - q < 0 by linarith)).not_ge hz
    · rintro rfl y
      rw [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos y.property (by linarith [y.property])

private lemma quantity_responses (δ f β K A eP qS qP : ℝ) (hf : f < 1) :
    IsQuantityEq δ f β K A eP qS qP ↔
      qS = max ((A + δ * eP - β * qP) / 2) 0 ∧
      qP = max ((A + eP - β * (1 + f) * qS) / 2) 0 := by
  have hs (x : ℝ) : sellerPayoffE δ f β A eP x qP =
      x * (A + δ * eP - β * qP - x) * (1 - f) := by
    unfold sellerPayoffE priceS
    ring
  have hp (y : ℝ) : platformPayoffE δ f β K A eP qS y =
      y * (A + eP - β * (1 + f) * qS - y) +
        (qS * (A + δ * eP - qS) * f - eP ^ 2 / 2 - K) := by
    unfold platformPayoffE priceS priceP
    ring
  unfold IsQuantityEq CompetingChains.Cournot.IsPureNash
  simp only [hs, hp, mul_le_mul_iff_left₀ (sub_pos.mpr hf), add_le_add_iff_right]
  constructor
  · rintro ⟨hS, hP, h₁, h₂⟩
    exact ⟨(quadratic_response _ _ hS).mp h₁, (quadratic_response _ _ hP).mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    have hS : 0 ≤ qS := by rw [h₁]; exact le_max_right _ _
    have hP : 0 ≤ qP := by rw [h₂]; exact le_max_right _ _
    exact ⟨hS, hP, (quadratic_response _ _ hS).mpr h₁, (quadratic_response _ _ hP).mpr h₂⟩

private lemma max_zero_cases (q x : ℝ) :
    q = max x 0 ↔ (q = x ∧ 0 ≤ q) ∨ (q = 0 ∧ x ≤ q) := by
  constructor
  · rintro rfl
    rcases le_total 0 x with h | h
    · rw [max_eq_left h]
      exact Or.inl ⟨rfl, h⟩
    · rw [max_eq_right h]
      exact Or.inr ⟨rfl, h⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact (max_eq_left h).symm
    · exact (max_eq_right h).symm

private lemma positive_platform {U T β b s p : ℝ} (hU : U ≤ T) (hT : 0 < T)
    (hβ : β ≤ 1) (hb : b < 2)
    (hs : s = max ((U - β * p) / 2) 0) (hp : (T - b * s) / 2 ≤ p) : 0 < p := by
  by_contra! h
  have hne : s ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hp
    linarith only [hT, hp, h]
  rcases (max_zero_cases _ _).mp hs with ⟨he, hn⟩ | ⟨hz, _⟩
  · have hpos := lt_of_le_of_ne hn hne.symm
    linarith only [he, hU, hp, h, mul_lt_mul_of_pos_right hb hpos,
      mul_le_mul_of_nonpos_right hβ h]
  · exact hne hz

private lemma eliminate_platform {δ f β A eP qS qP : ℝ}
    (hd : 0 < 4 - β ^ 2 * (1 + f)) (hp : qP = (A + eP - β * (1 + f) * qS) / 2) :
    qS = max ((A + δ * eP - β * qP) / 2) 0 ↔
      qS = max ((2 - β) / (4 - β ^ 2 * (1 + f)) * (A + eP)
                - 2 * (1 - δ) / (4 - β ^ 2 * (1 + f)) * eP) 0 := by
  rw [hp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, max_zero_cases,
    max_zero_cases, eq_div_iff hd.ne', div_le_iff₀ hd]
  refine or_congr (and_congr ?_ Iff.rfl) (and_congr Iff.rfl ?_)
  · constructor <;> intro h <;> linarith only [h]
  · constructor <;> intro h <;> linarith only [h]

theorem solution (δ f β K a eS eP qS qP : ℝ) (hbox : InBox δ f β)
    (hA : 0 < a + eS) (heP : 0 ≤ eP) :
    IsQuantityEq δ f β K (a + eS) eP qS qP ↔
      (qS = max ((2 - β) / (4 - β ^ 2 * (1 + f)) * (a + eS + eP)
                  - 2 * (1 - δ) / (4 - β ^ 2 * (1 + f)) * eP) 0 ∧
        qP = (a + eS + eP - β * (1 + f) * qS) / 2) := by
  obtain ⟨_, hδ, hf, hf', hβ, hβ'⟩ := hbox
  have hb : β * (1 + f) < 2 := by
    linarith only [hf', mul_le_mul_of_nonneg_right hβ' (show 0 ≤ 1 + f by positivity)]
  have hd : 0 < 4 - β ^ 2 * (1 + f) := by
    linarith only [hb, mul_le_mul_of_nonneg_right hβ' (show 0 ≤ β * (1 + f) by positivity)]
  have hU : a + eS + δ * eP ≤ a + eS + eP := by
    linarith only [mul_le_mul_of_nonneg_right hδ heP]
  have pos := positive_platform (s := qS) (p := qP) hU (add_pos_of_pos_of_nonneg hA heP) hβ' hb
  rw [quantity_responses _ _ _ _ _ _ _ _ hf']
  constructor
  · rintro ⟨hs, hp⟩
    have hp0 := pos hs ((le_max_left _ _).trans_eq hp.symm)
    have he : qP = (a + eS + eP - β * (1 + f) * qS) / 2 := by
      rcases (max_zero_cases _ _).mp hp with h | h
      · exact h.1
      · exact absurd h.1 hp0.ne'
    exact ⟨(eliminate_platform hd he).mp hs, he⟩
  · rintro ⟨hs, hp⟩
    have hs' := (eliminate_platform (δ := δ) hd hp).mpr hs
    have hp0 := pos hs' hp.ge
    exact ⟨hs', (max_zero_cases _ _).mpr (Or.inl ⟨hp, hp0.le⟩)⟩
