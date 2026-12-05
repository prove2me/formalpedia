-- Prove2me | solution 1 for QuantumEcon.Duopoly.prop2_threshold
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:32:52.249549+00:00
-- url     : https://prove2.me/submissions/e71b7915-933a-46db-86a5-c96fc9a0728a

import Definitions.hex_83.hex_d7.Def_QuantumEcon_Duopoly_Setting

open QuantumEcon.Duopoly

theorem solution (P : QuantumEcon.Duopoly.Params) (hP : QuantumEcon.Duopoly.Standing P)
    (hL : QuantumEcon.Duopoly.Lemma1Cond P) :
    QuantumEcon.Duopoly.xStar₂ P < QuantumEcon.Duopoly.xStar₁ P ↔
      QuantumEcon.Duopoly.prop2Threshold P < P.B₂ := by
  obtain ⟨hγ0, hγ1, hc1, hcc, hca, hB1, hB2⟩ := hP
  obtain ⟨haS, h1, h2⟩ := hL
  rw [max_lt_iff] at h1 h2
  obtain ⟨h1h, h1hh⟩ := h1
  obtain ⟨h2h, h2hh⟩ := h2
  set a := P.a
  set c := P.c
  set γ := P.γ
  set B₁ := P.B₁
  set B₂ := P.B₂
  set E := 4 - γ ^ 2 with hE
  have hE3 : 3 ≤ E := by nlinarith
  have hD : (-4 + γ ^ 2) = -E := by rw [hE]; ring
  have hg : 0 < 2 - γ := by linarith
  set K₁ := a * (2 - γ) - c * (2 * c - γ) with hK₁
  set K₂ := a * (2 - γ) - 2 * c + c ^ 2 * γ with hK₂
  have hK1 : 0 < K₁ := by
    unfold aStar at haS
    rw [div_lt_iff_of_neg (by linarith)] at haS
    simp only [hK₁]; nlinarith
  have hK21 : K₂ - K₁ = c * (c - 1) * (2 + γ) := by simp only [hK₁, hK₂]; ring
  have hK2 : 0 < K₂ := by
    have : 0 ≤ c * (c - 1) * (2 + γ) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hu1 : 0 < B₁ * E ^ 2 - 8 := by
    unfold Bhh at h1hh; rw [hD, div_lt_iff₀ (by nlinarith)] at h1hh; nlinarith
  have hu2 : 0 < B₂ * E ^ 2 - 8 := by
    unfold Bhh at h2hh; rw [hD, div_lt_iff₀ (by nlinarith)] at h2hh; nlinarith
  have hb1 : 4 * (a - c ^ 2) < B₁ * (K₁ * E) := by
    unfold Bh₁ at h1h
    have : (c * (2 * c - γ) + a * (-2 + γ)) * (-4 + γ ^ 2) = K₁ * E := by
      rw [hD]; simp only [hK₁]; ring
    rw [this, div_lt_iff₀ (by positivity)] at h1h; linarith
  have hb2 : 4 * (a - c) < B₂ * (K₂ * E) := by
    unfold Bh₂ at h2h
    have : (-4 + γ ^ 2) * (a * (-2 + γ) + c * (2 - c * γ)) = K₂ * E := by
      rw [hD]; simp only [hK₂]; ring
    rw [this, div_lt_iff₀ (by positivity)] at h2h; linarith
  have hv1 : 4 * γ * K₂ < (B₁ * E ^ 2 - 8) * K₁ := by
    have : (B₁ * E ^ 2 - 8) * K₁ - 4 * γ * K₂ = E * (B₁ * (K₁ * E) - 4 * (a - c ^ 2)) := by
      simp only [hK₁, hK₂, hE]; ring
    nlinarith
  have hv2 : 4 * γ * K₁ < (B₂ * E ^ 2 - 8) * K₂ := by
    have : (B₂ * E ^ 2 - 8) * K₂ - 4 * γ * K₁ = E * (B₂ * (K₂ * E) - 4 * (a - c)) := by
      simp only [hK₁, hK₂, hE]; ring
    nlinarith
  have hprod : 16 * γ ^ 2 < (B₁ * E ^ 2 - 8) * (B₂ * E ^ 2 - 8) := by
    have hp1 : 0 ≤ 4 * γ * K₂ := by positivity
    have hp2 : 0 ≤ 4 * γ * K₁ := by positivity
    have := mul_lt_mul'' hv1 hv2 hp1 hp2
    have hKK : 0 < K₁ * K₂ := mul_pos hK1 hK2
    have e1 : 4 * γ * K₂ * (4 * γ * K₁) = 16 * γ ^ 2 * (K₁ * K₂) := by ring
    have e2 : (B₁ * E ^ 2 - 8) * K₁ * ((B₂ * E ^ 2 - 8) * K₂) =
        (B₁ * E ^ 2 - 8) * (B₂ * E ^ 2 - 8) * (K₁ * K₂) := by ring
    rw [e1, e2] at this
    exact lt_of_mul_lt_mul_right this hKK.le
  have hF : Fden P < 0 := by
    have : E * Fden P = -((B₁ * E ^ 2 - 8) * (B₂ * E ^ 2 - 8) - 16 * γ ^ 2) := by
      unfold Fden; rw [hD]; simp only [hE]; ring
    nlinarith
  have hEK : 0 < E * K₂ := by positivity
  have hT : prop2Threshold P = (4 * c * (c - 1) + B₁ * K₁ * E) / (E * K₂) := by
    unfold prop2Threshold
    congr 1
    · rw [hD]; simp only [hK₁]; ring
    · rw [hD]; simp only [hK₂]; ring
  have hx : xStar₁ P - xStar₂ P = 4 * (4 * c * (c - 1) + B₁ * K₁ * E - B₂ * (E * K₂)) / Fden P := by
    unfold xStar₁ xStar₂
    rw [← sub_div]
    congr 1
    rw [hD]; simp only [hK₁, hK₂, hE]; ring
  rw [hT, div_lt_iff₀ hEK, ← sub_pos, hx]
  constructor
  · intro h
    by_contra hn
    have : 4 * (4 * c * (c - 1) + B₁ * K₁ * E - B₂ * (E * K₂)) / Fden P ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by linarith) hF.le
    linarith
  · intro h
    exact div_pos_of_neg_of_neg (by linarith) hF
