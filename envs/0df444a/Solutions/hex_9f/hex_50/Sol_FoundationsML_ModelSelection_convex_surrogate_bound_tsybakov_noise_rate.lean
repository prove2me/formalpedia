-- Prove2me | solution 1 for FoundationsML.ModelSelection.convex_surrogate_bound_tsybakov_noise_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:50:48.111003+00:00
-- url     : https://prove2.me/submissions/f93c4345-fc5b-431a-9df7-11f93e6bcfa2

import Theorems.hex_c8.hex_98.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_tsybakov_noise

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (s c : ℝ) (hs : 1 ≤ s) (hc : 0 < c)
    (hbound : ∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x)))
    (B κ : ℝ) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (htsy : ∀ t > 0, DX.real {x | |2 * η x - 1| ≤ t} ≤ B * t ^ κ)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      (B + (2 * c) ^ s) *
        (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) ^ ((κ + 1) / (κ + s)) := by
  have key := convex_surrogate_bound_tsybakov_noise DX η hη_meas hη Φ hΦconv hΦmono hΦstar
    hΦstar_meas hΦstar_min hΦstar_int s c hs hc hbound B κ hB hκ htsy h hh_meas hh_int
  set Δ := ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar with hΔ
  set E := ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) with hE
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ, sub_nonneg]
    unfold ExpectedPhiLoss
    exact integral_mono hΦstar_int hh_int (fun x => hΦstar_min x (h x))
  have hks : 0 < κ + s := by linarith
  have hk1 : 0 < κ + 1 := by linarith
  clear_value Δ E
  rcases hΔ0.lt_or_eq with hpos | hzero
  · set t := Δ ^ (1 / (κ + s)) with ht
    have htpos : 0 < t := Real.rpow_pos_of_pos hpos _
    have h1 : t ^ (κ + 1) = Δ ^ ((κ + 1) / (κ + s)) := by
      rw [ht, ← Real.rpow_mul hpos.le]; congr 1; field_simp
    have h2 : t ^ (1 - s) * Δ = Δ ^ ((κ + 1) / (κ + s)) := by
      rw [ht, ← Real.rpow_mul hpos.le]
      conv_lhs => rw [show Δ ^ (1 / (κ + s) * (1 - s)) * Δ =
        Δ ^ (1 / (κ + s) * (1 - s)) * Δ ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hpos]; congr 1; field_simp; ring
    have := key t htpos
    calc E ≤ B * t ^ (κ + 1) + (2 * c) ^ s * t ^ (1 - s) * Δ := this
      _ = (B + (2 * c) ^ s) * Δ ^ ((κ + 1) / (κ + s)) := by
          rw [mul_assoc ((2 * c) ^ s), h2, h1]; ring
  · subst hzero
    have hexp : 0 < (κ + 1) / (κ + s) := div_pos hk1 hks
    rw [Real.zero_rpow hexp.ne', mul_zero]
    by_contra hcon
    push Not at hcon
    set t := min 1 (E / (2 * (B + 1))) with ht
    have hB1 : 0 < B + 1 := by linarith
    have htpos : 0 < t := lt_min one_pos (div_pos hcon (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have htle : t ≤ E / (2 * (B + 1)) := min_le_right _ _
    have hpow : t ^ (κ + 1) ≤ t := by
      calc t ^ (κ + 1) ≤ t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by linarith)
        _ = t := Real.rpow_one t
    have := key t htpos
    rw [mul_zero, add_zero] at this
    have hBt : B * t ^ (κ + 1) ≤ B * t := mul_le_mul_of_nonneg_left hpow hB
    have : B * t < E := by
      have h3 : (B + 1) * t ≤ E / 2 := by
        calc (B + 1) * t ≤ (B + 1) * (E / (2 * (B + 1))) := mul_le_mul_of_nonneg_left htle hB1.le
          _ = E / 2 := by field_simp
      nlinarith
    linarith
