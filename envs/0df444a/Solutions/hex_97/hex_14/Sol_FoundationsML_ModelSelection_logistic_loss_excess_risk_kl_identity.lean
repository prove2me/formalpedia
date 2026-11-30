-- Prove2me | solution 1 for FoundationsML.ModelSelection.logistic_loss_excess_risk_kl_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:06:33.273066+00:00
-- url     : https://prove2.me/submissions/0c664d4c-8d6d-4c9d-a7b7-38d83e4360a8

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

lemma lkl_mul_log_mul (a b : ℝ) (hb : 0 < b) :
    a * Real.log (a * b) = a * Real.log a + a * Real.log b := by
  rcases eq_or_ne a 0 with ha | ha
  · subst ha; simp
  · rw [Real.log_mul ha hb.ne']; ring

lemma lkl_negMulLog_le (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : |a * Real.log a| ≤ 1 := by
  rcases eq_or_lt_of_le h0 with ha | ha
  · subst ha; simp
  · have hl : Real.log a ≤ 0 := Real.log_nonpos h0 h1
    have hl2 : 1 - 1 / a ≤ Real.log a := by
      have := Real.one_sub_inv_le_log_of_pos ha; simpa [one_div] using this
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 hl)]
    have : a * (1 - 1 / a) ≤ a * Real.log a := mul_le_mul_of_nonneg_left hl2 h0
    have e : a * (1 - 1 / a) = a - 1 := by field_simp
    linarith

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX =
      ∫ x, (η x * Real.logb 2 (η x * (1 + Real.exp (-h x))) +
        (1 - η x) * Real.logb 2 ((1 - η x) * (1 + Real.exp (h x)))) ∂DX := by
  have hpt : ∀ x, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x) -
      (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) =
      η x * Real.logb 2 (η x * (1 + Real.exp (-h x))) +
        (1 - η x) * Real.logb 2 ((1 - η x) * (1 + Real.exp (h x))) := by
    intro x
    simp only [PhiLossPointwise, Real.logb]
    have p1 : 0 < 1 + Real.exp (-h x) := by positivity
    have p2 : 0 < 1 + Real.exp (h x) := by positivity
    have e1 : η x * (Real.log (η x * (1 + Real.exp (-h x))) / Real.log 2) =
        (η x * Real.log (η x) + η x * Real.log (1 + Real.exp (-h x))) / Real.log 2 := by
      rw [← lkl_mul_log_mul _ _ p1]; ring
    have e2 : (1 - η x) * (Real.log ((1 - η x) * (1 + Real.exp (h x))) / Real.log 2) =
        ((1 - η x) * Real.log (1 - η x) + (1 - η x) * Real.log (1 + Real.exp (h x))) /
          Real.log 2 := by
      rw [← lkl_mul_log_mul _ _ p2]; ring
    rw [e1, e2]
    ring
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hg_int : Integrable
      (fun x => -(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) DX := by
    refine Integrable.of_bound (by simp only [Real.logb]; fun_prop : Measurable _).aestronglyMeasurable 4
      (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨h0, h1⟩ := hη x
    have b1 := lkl_negMulLog_le (η x) h0 h1
    have b2 := lkl_negMulLog_le (1 - η x) (by linarith) (by linarith)
    simp only [Real.logb]
    rw [show -(η x * (Real.log (η x) / Real.log 2)) - (1 - η x) * (Real.log (1 - η x) / Real.log 2)
      = -(η x * Real.log (η x) + (1 - η x) * Real.log (1 - η x)) / Real.log 2 by ring,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by linarith : (0:ℝ) < Real.log 2),
      div_le_iff₀ (by linarith)]
    have := abs_add_le (η x * Real.log (η x)) ((1 - η x) * Real.log (1 - η x))
    linarith
  unfold ExpectedPhiLoss
  rw [← integral_sub hh_int hg_int]
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)
