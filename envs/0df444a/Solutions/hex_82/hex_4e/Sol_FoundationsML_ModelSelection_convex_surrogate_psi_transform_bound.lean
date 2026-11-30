-- Prove2me | solution 1 for FoundationsML.ModelSelection.convex_surrogate_psi_transform_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:28:00.39869+00:00
-- url     : https://prove2.me/submissions/82a85911-be60-4430-8c92-18448bca5e86

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_04.hex_ff.Thm_FoundationsML_ModelSelection_phi_zero_le_phi_loss_of_disagreement
import Theorems.hex_0d.hex_b5.Thm_FoundationsML_ModelSelection_excess_error_eq_bayes_score_indicator_diff
import Theorems.hex_c9.hex_cf.Thm_FoundationsML_ModelSelection_bayes_score_indicator_diff_eq_abs

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (hΦmono : Monotone Φ)
    (hΦstar : X → ℝ) (hΦstar_meas : Measurable hΦstar)
    (hΦstar_min : ∀ x u, PhiLossPointwise η Φ x (hΦstar x) ≤ PhiLossPointwise η Φ x u)
    (hΦstar_int : Integrable (fun x => PhiLossPointwise η Φ x (hΦstar x)) DX)
    (ψ : ℝ → ℝ) (hψconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) ψ) (hψcont : Continuous ψ)
    (hψ0 : ψ 0 ≤ 0)
    (hψbound : ∀ x, ψ |2 * η x - 1| ≤ Φ 0 - PhiLossPointwise η Φ x (hΦstar x))
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ψ (ScoringRisk DX η h - ScoringRisk DX η (BayesScore η)) ≤
      ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar := by
  let D : X → Prop := fun x => (h x < 0 ∧ 0 ≤ BayesScore η x) ∨ (0 ≤ h x ∧ BayesScore η x < 0)
  let Z : X → ℝ := fun x => 2 * |BayesScore η x| * (if D x then (1 : ℝ) else 0)
  have hb_meas : Measurable (fun x => BayesScore η x) := by
    unfold BayesScore; fun_prop
  have hDmeas : MeasurableSet {x | D x} := by
    have h1 : MeasurableSet {x | h x < 0} := measurableSet_lt hh_meas measurable_const
    have h2 : MeasurableSet {x | 0 ≤ BayesScore η x} := measurableSet_le measurable_const hb_meas
    have h3 : MeasurableSet {x | 0 ≤ h x} := measurableSet_le measurable_const hh_meas
    have h4 : MeasurableSet {x | BayesScore η x < 0} := measurableSet_lt hb_meas measurable_const
    exact (h1.inter h2).union (h3.inter h4)
  have hZmeas : Measurable Z := by
    have : Measurable (fun x => if D x then (1 : ℝ) else 0) :=
      Measurable.ite hDmeas measurable_const measurable_const
    exact (measurable_const.mul hb_meas.abs).mul this
  have hb_le : ∀ x, |BayesScore η x| ≤ 1 / 2 := by
    intro x; unfold BayesScore; rw [abs_le]; constructor <;> linarith [(hη x).1, (hη x).2]
  have hZ01 : ∀ x, Z x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    have := hb_le x
    have := abs_nonneg (BayesScore η x)
    simp only [Z]
    split_ifs <;> constructor <;> linarith
  have hZint : Integrable Z DX :=
    Integrable.of_bound hZmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ01 x).1]; exact (hZ01 x).2)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψcont.continuousOn : ContinuousOn ψ (Set.Icc (0 : ℝ) 1))
  have hψZint : Integrable (ψ ∘ Z) DX :=
    Integrable.of_bound (hψcont.measurable.comp hZmeas).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC (Z x) (hZ01 x))
  have hR : ScoringRisk DX η h - ScoringRisk DX η (BayesScore η) = ∫ x, Z x ∂DX := by
    rw [excess_error_eq_bayes_score_indicator_diff DX η hη_meas hη h hh_meas]
    congr 1; funext x
    have := bayes_score_indicator_diff_eq_abs (h x) (BayesScore η x)
    simp only [Z, D]
    rw [mul_assoc, this]; ring
  have hJ : ψ (∫ x, Z x ∂DX) ≤ ∫ x, ψ (Z x) ∂DX :=
    hψconv.map_integral_le hψcont.continuousOn isClosed_Icc
      (Filter.Eventually.of_forall hZ01) hZint hψZint
  have hpt : ∀ x, ψ (Z x) ≤ PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x) := by
    intro x
    have hex : 0 ≤ PhiLossPointwise η Φ x (h x) - PhiLossPointwise η Φ x (hΦstar x) := by
      linarith [hΦstar_min x (h x)]
    by_cases hD : D x
    · have hZ : Z x = |2 * η x - 1| := by
        simp only [Z, if_pos hD, mul_one]
        unfold BayesScore
        rw [show 2 * η x - 1 = 2 * (η x - 1 / 2) by ring, abs_mul, abs_two]
      have hdis : h x * BayesScore η x ≤ 0 := by
        rcases hD with ⟨p1, p2⟩ | ⟨p1, p2⟩
        · exact mul_nonpos_of_nonpos_of_nonneg p1.le p2
        · exact mul_nonpos_of_nonneg_of_nonpos p1 p2.le
      have hΦ0 := phi_zero_le_phi_loss_of_disagreement η Φ hΦconv hΦmono x (hη x) (h x) hdis
      rw [hZ]
      have := hψbound x
      linarith
    · have hZ : Z x = 0 := by simp only [Z, if_neg hD, mul_zero]
      rw [hZ]; linarith
  have hI : ∫ x, ψ (Z x) ∂DX ≤ ExpectedPhiLoss DX η Φ h - ExpectedPhiLoss DX η Φ hΦstar := by
    unfold ExpectedPhiLoss
    rw [← integral_sub hh_int hΦstar_int]
    exact integral_mono hψZint (hh_int.sub hΦstar_int) hpt
  rw [hR]; exact hJ.trans hI
