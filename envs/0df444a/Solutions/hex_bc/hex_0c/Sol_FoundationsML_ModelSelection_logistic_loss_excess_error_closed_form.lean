-- Prove2me | solution 1 for FoundationsML.ModelSelection.logistic_loss_excess_error_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:12:04.038225+00:00
-- url     : https://prove2.me/submissions/5a0f45f7-98ab-4712-85e0-0d3cb35d5e14

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Theorems.hex_8b.hex_80.Thm_FoundationsML_ModelSelection_logistic_loss_excess_error_bound
import Theorems.hex_0a.hex_1e.Thm_FoundationsML_ModelSelection_logistic_phi_loss_pointwise_min

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable
      (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (h x)) DX) :
    ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) ≤
      Real.sqrt 2 * (ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) h -
        ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX) ^ (1 / 2 : ℝ) := by
  set g : X → ℝ := fun x => Real.log (η x / (1 - η x)) with hg
  have hgm : Measurable g := (hη_meas.div (measurable_const.sub hη_meas)).log
  have hval : ∀ x, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (g x) =
      -(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x) := by
    intro x
    unfold PhiLossPointwise
    exact (logistic_phi_loss_pointwise_min (η x) (hη x).1.le (hη x).2.le).2 (hη x).1 (hη x).2
  have hmin : ∀ x u, PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (g x) ≤
      PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x u := by
    intro x u
    rw [hval]
    exact (logistic_phi_loss_pointwise_min (η x) (hη x).1.le (hη x).2.le).1 u
  have hsm : Measurable (fun x => -(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) := by
    simp only [Real.logb]
    exact (hη_meas.mul (hη_meas.log.div_const _)).neg.sub
      ((measurable_const.sub hη_meas).mul ((measurable_const.sub hη_meas).log.div_const _))
  have hgi : Integrable
      (fun x => PhiLossPointwise η (fun t => Real.logb 2 (1 + Real.exp t)) x (g x)) DX := by
    simp_rw [hval]
    refine (integrable_const (1 : ℝ)).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have h0 := (hη x).1
    have h1 := (hη x).2
    have hup := (logistic_phi_loss_pointwise_min (η x) h0.le h1.le).1 0
    simp only [neg_zero, Real.exp_zero] at hup
    norm_num at hup
    have l1 : Real.logb 2 (η x) < 0 := Real.logb_neg (by norm_num) h0 h1
    have l2 : Real.logb 2 (1 - η x) < 0 := Real.logb_neg (by norm_num) (by linarith) (by linarith)
    have hnn : 0 ≤ -(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x) := by
      nlinarith [mul_neg_of_pos_of_neg h0 l1, mul_neg_of_pos_of_neg (by linarith : (0:ℝ) < 1 - η x) l2]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith
  have key := logistic_loss_excess_error_bound DX η hη_meas (fun x => ⟨(hη x).1.le, (hη x).2.le⟩)
    g hgm hmin hgi h hh_meas hh_int
  have he : ExpectedPhiLoss DX η (fun t => Real.logb 2 (1 + Real.exp t)) g =
      ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX := by
    unfold ExpectedPhiLoss
    exact integral_congr_ae (Filter.Eventually.of_forall hval)
  rw [he] at key
  exact key
