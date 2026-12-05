-- Prove2me | solution 1 for QuantumEcon.Duopoly.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:14:37.782244+00:00
-- url     : https://prove2.me/submissions/290d6be8-073d-4068-a4ea-98fae088a16a

import Definitions.hex_83.hex_d7.Def_QuantumEcon_Duopoly_Setting

open QuantumEcon.Duopoly

lemma quad_strictConcave (f : ℝ → ℝ) (A B C : ℝ) (hA : A < 0)
    (hf : ∀ y, f y = A * y ^ 2 + B * y + C) : StrictConcaveOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, hf]
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hxy' : 0 < (x - y) ^ 2 := by
    have : x - y ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  have : 0 < a * (1 - a) * (x - y) ^ 2 := by
    have := mul_pos ha hb; positivity
  nlinarith

lemma conc₁ (P : Params) (hDne : (-4 + P.γ ^ 2) ≠ 0)
    (hA : 8 - P.B₁ * (-4 + P.γ ^ 2) ^ 2 < 0) (x₂ : ℝ) :
    StrictConcaveOn ℝ Set.univ (fun y => profit₁ P y (qStar₁ P y x₂) (qStar₂ P y x₂)) := by
  have : ∀ y, profit₁ P y (qStar₁ P y x₂) (qStar₂ P y x₂) =
      (8 - P.B₁ * (-4 + P.γ ^ 2) ^ 2) / (2 * (-4 + P.γ ^ 2) ^ 2) * y ^ 2 +
        (profit₁ P 1 (qStar₁ P 1 x₂) (qStar₂ P 1 x₂) -
          profit₁ P (-1) (qStar₁ P (-1) x₂) (qStar₂ P (-1) x₂)) / 2 * y +
        profit₁ P 0 (qStar₁ P 0 x₂) (qStar₂ P 0 x₂) := by
      intro y
      simp only [profit₁, qStar₁, qStar₂]
      field_simp
      ring
  exact quad_strictConcave _ _ _ _ (div_neg_of_neg_of_pos hA (by positivity)) this

lemma conc₂ (P : Params) (hDne : (-4 + P.γ ^ 2) ≠ 0)
    (hA : 8 - P.B₂ * (-4 + P.γ ^ 2) ^ 2 < 0) (x₁ : ℝ) :
    StrictConcaveOn ℝ Set.univ (fun y => profit₂ P y (qStar₁ P x₁ y) (qStar₂ P x₁ y)) := by
  have : ∀ y, profit₂ P y (qStar₁ P x₁ y) (qStar₂ P x₁ y) =
      (8 - P.B₂ * (-4 + P.γ ^ 2) ^ 2) / (2 * (-4 + P.γ ^ 2) ^ 2) * y ^ 2 +
        (profit₂ P 1 (qStar₁ P x₁ 1) (qStar₂ P x₁ 1) -
          profit₂ P (-1) (qStar₁ P x₁ (-1)) (qStar₂ P x₁ (-1))) / 2 * y +
        profit₂ P 0 (qStar₁ P x₁ 0) (qStar₂ P x₁ 0) := by
      intro y
      simp only [profit₂, qStar₁, qStar₂]
      field_simp
      ring
  exact quad_strictConcave _ _ _ _ (div_neg_of_neg_of_pos hA (by positivity)) this

theorem solution (P : QuantumEcon.Duopoly.Params) (hP : QuantumEcon.Duopoly.Standing P)
    (hL : QuantumEcon.Duopoly.Lemma1Cond P) :
    0 < QuantumEcon.Duopoly.xStar₁ P ∧ 0 < QuantumEcon.Duopoly.xStar₂ P ∧
    (∀ x₂ : ℝ, StrictConcaveOn ℝ Set.univ
      (fun y => QuantumEcon.Duopoly.profit₁ P y (QuantumEcon.Duopoly.qStar₁ P y x₂)
        (QuantumEcon.Duopoly.qStar₂ P y x₂))) ∧
    (∀ x₁ : ℝ, StrictConcaveOn ℝ Set.univ
      (fun y => QuantumEcon.Duopoly.profit₂ P y (QuantumEcon.Duopoly.qStar₁ P x₁ y)
        (QuantumEcon.Duopoly.qStar₂ P x₁ y))) := by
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
  -- a > a* ⟹ K₁ > 0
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
  -- second-order thresholds
  have hu1 : 0 < B₁ * E ^ 2 - 8 := by
    unfold Bhh at h1hh; rw [hD, div_lt_iff₀ (by nlinarith)] at h1hh; nlinarith
  have hu2 : 0 < B₂ * E ^ 2 - 8 := by
    unfold Bhh at h2hh; rw [hD, div_lt_iff₀ (by nlinarith)] at h2hh; nlinarith
  -- B̂ thresholds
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold xStar₁
    apply div_pos_of_neg_of_neg _ hF
    have : 4 * (a * (4 - B₂ * (-2 + γ) ^ 2 * (2 + γ)) +
        c * (-4 + B₂ * (-2 + c * γ) * (-4 + γ ^ 2))) = 4 * (4 * (a - c) - B₂ * (K₂ * E)) := by
      rw [hD]; simp only [hK₂, hE]; ring
    rw [this]; linarith
  · unfold xStar₂
    apply div_pos_of_neg_of_neg _ hF
    have : 4 * (-4 * c ^ 2 - B₁ * c * (2 * c - γ) * (-4 + γ ^ 2) +
        a * (4 - B₁ * (-2 + γ) ^ 2 * (2 + γ))) = 4 * (4 * (a - c ^ 2) - B₁ * (K₁ * E)) := by
      rw [hD]; simp only [hK₁, hE]; ring
    rw [this]; linarith
  · have hDne : (-4 + γ ^ 2) ≠ 0 := by rw [hD]; linarith
    exact conc₁ P hDne (by rw [hD, neg_sq]; linarith)
  · have hDne : (-4 + γ ^ 2) ≠ 0 := by rw [hD]; linarith
    exact conc₂ P hDne (by rw [hD, neg_sq]; linarith)
