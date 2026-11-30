-- Prove2me | solution 1 for FoundationsML.ModelSelection.scoring_risk_le_expected_phi_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:25.357239+00:00
-- url     : https://prove2.me/submissions/aaf2a827-b8e4-4949-baac-a0feacde9194

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (Φ : ℝ → ℝ) (hΦ : ∀ u, (if u ≤ 0 then (1 : ℝ) else 0) ≤ Φ (-u))
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Φ x (h x)) DX) :
    ScoringRisk DX η h ≤ ExpectedPhiLoss DX η Φ h := by
  unfold ScoringRisk ExpectedPhiLoss
  have m1 : Measurable (fun x => if h x < 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt hh_meas measurable_const) measurable_const measurable_const
  have m2 : Measurable (fun x => if h x ≥ 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const hh_meas) measurable_const measurable_const
  have hint : Integrable (fun x => η x * (if h x < 0 then (1 : ℝ) else 0) +
      (1 - η x) * (if h x ≥ 0 then (1 : ℝ) else 0)) DX := by
    refine Integrable.of_bound ((hη_meas.mul m1).add
      ((measurable_const.sub hη_meas).mul m2)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => ?_))
    obtain ⟨a, b⟩ := hη x
    rw [Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> linarith
  refine integral_mono hint hh_int (fun x => ?_)
  obtain ⟨a, b⟩ := hη x
  have p1 := hΦ (h x)
  have p2 := hΦ (-h x)
  rw [neg_neg] at p2
  have q1 : (if h x < 0 then (1 : ℝ) else 0) ≤ Φ (-h x) := by
    refine le_trans ?_ p1
    by_cases A : h x < 0
    · rw [if_pos A, if_pos A.le]
    · rw [if_neg A]; split_ifs <;> norm_num
  have q2 : (if h x ≥ 0 then (1 : ℝ) else 0) ≤ Φ (h x) := by
    refine le_trans ?_ p2
    by_cases A : h x ≥ 0
    · rw [if_pos A, if_pos (by linarith)]
    · rw [if_neg A]; split_ifs <;> norm_num
  simp only [PhiLossPointwise]
  have := mul_le_mul_of_nonneg_left q1 a
  have := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 1 - η x by linarith)
  linarith
