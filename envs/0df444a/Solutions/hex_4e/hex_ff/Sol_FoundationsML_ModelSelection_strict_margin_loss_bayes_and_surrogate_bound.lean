-- Prove2me | solution 1 for FoundationsML.ModelSelection.strict_margin_loss_bayes_and_surrogate_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:41:27.229894+00:00
-- url     : https://prove2.me/submissions/8649a7c2-db50-42c5-9f8b-a82ec7f38d15

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_76.hex_1d.Thm_FoundationsML_ModelSelection_convex_surrogate_bound_of_zero_le

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, (η x * (if (0 : ℝ) < 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if (0 : ℝ) > 0 then (1 : ℝ) else 0)) ∂DX) = 0 ∧
    (∀ h : X → ℝ, 0 ≤ ∫ x, (η x * (if h x < 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if h x > 0 then (1 : ℝ) else 0)) ∂DX) ∧
    ∀ (Φ : ℝ → ℝ), ConvexOn ℝ Set.univ Φ → (∀ w, 0 ≤ w → Φ 0 ≤ Φ w) →
    ∀ (hΦstar : X → ℝ), Measurable hΦstar →
    (∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u) →
    Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX →
    ∀ (s c : ℝ), 1 ≤ s → 0 < c →
    (∀ x, |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦstar x))) →
    ∀ (h : X → ℝ), Measurable h →
    Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX →
    ∫ x, (η x * (if h x < 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if h x > 0 then (1 : ℝ) else 0)) ∂DX ≤
      ScoringRisk DX η (BayesScore η) +
        2 * c * (ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar) ^ (1 / s) := by
  refine ⟨by simp, fun h => ?_, ?_⟩
  · refine integral_nonneg (fun x => ?_)
    obtain ⟨a, b⟩ := hη x
    have : 0 ≤ 1 - η x := by linarith
    simp only [Pi.zero_apply]
    positivity
  intro Φ hΦconv hΦzero hΦstar hΦstar_meas hΦstar_min hΦstar_int s c hs hc hbound h hh hh_int
  have key := convex_surrogate_bound_of_zero_le DX η hη_meas hη Φ hΦconv hΦzero hΦstar
    hΦstar_meas hΦstar_min hΦstar_int s c hs hc hbound h hh hh_int
  have m1 : Measurable (fun x => if h x < 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt hh measurable_const) measurable_const measurable_const
  have m2 : Measurable (fun x => if h x ≥ 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const hh) measurable_const measurable_const
  have hint : Integrable (fun x => η x * (if h x < 0 then (1 : ℝ) else 0) +
      (1 - η x) * (if h x ≥ 0 then (1 : ℝ) else 0)) DX := by
    refine Integrable.of_bound ((hη_meas.mul m1).add
      ((measurable_const.sub hη_meas).mul m2)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => ?_))
    obtain ⟨a, b⟩ := hη x
    rw [Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> linarith
  have hle : ∫ x, (η x * (if h x < 0 then (1 : ℝ) else 0) +
        (1 - η x) * (if h x > 0 then (1 : ℝ) else 0)) ∂DX ≤ ScoringRisk DX η h := by
    unfold ScoringRisk
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => ?_)) hint
      (Filter.Eventually.of_forall (fun x => ?_))
    · obtain ⟨a, b⟩ := hη x
      have : 0 ≤ 1 - η x := by linarith
      simp only [Pi.zero_apply]; positivity
    · obtain ⟨a, b⟩ := hη x
      have hb : 0 ≤ 1 - η x := by linarith
      have : (if h x > 0 then (1 : ℝ) else 0) ≤ (if h x ≥ 0 then (1 : ℝ) else 0) := by
        by_cases hp : h x > 0
        · rw [if_pos hp, if_pos hp.le]
        · rw [if_neg hp]; exact ite_nonneg zero_le_one le_rfl
      have := mul_le_mul_of_nonneg_left this hb
      linarith
  linarith
