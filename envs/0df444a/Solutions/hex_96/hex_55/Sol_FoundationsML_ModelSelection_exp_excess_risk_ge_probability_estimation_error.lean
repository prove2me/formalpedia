-- Prove2me | solution 1 for FoundationsML.ModelSelection.exp_excess_risk_ge_probability_estimation_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:50:32.124126+00:00
-- url     : https://prove2.me/submissions/3da93add-deda-49d7-84ff-f4d1e4844f5f

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (h : X → ℝ) (hh_meas : Measurable h)
    (hh_int : Integrable (fun x => PhiLossPointwise η Real.exp x (h x)) DX) :
    ∫ x, (η x - 1 / (1 + Real.exp (-(2 * h x)))) ^ 2 ∂DX ≤
      ExpectedPhiLoss DX η Real.exp h - ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX := by
  have hpt : ∀ x, PhiLossPointwise η Real.exp x (h x) - 2 * Real.sqrt (η x * (1 - η x)) =
      (Real.sqrt (η x) * Real.exp (-h x / 2) - Real.sqrt (1 - η x) * Real.exp (h x / 2)) ^ 2 := by
    intro x
    obtain ⟨h0, h1⟩ := hη x
    simp only [PhiLossPointwise]
    have s1 : Real.sqrt (η x) ^ 2 = η x := Real.sq_sqrt h0
    have s2 : Real.sqrt (1 - η x) ^ 2 = 1 - η x := Real.sq_sqrt (by linarith)
    have e1 : Real.exp (-h x / 2) ^ 2 = Real.exp (-h x) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Real.exp (h x / 2) ^ 2 = Real.exp (h x) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : Real.exp (-h x / 2) * Real.exp (h x / 2) = 1 := by
      rw [← Real.exp_add, show -h x / 2 + h x / 2 = 0 by ring, Real.exp_zero]
    have sq : Real.sqrt (η x * (1 - η x)) = Real.sqrt (η x) * Real.sqrt (1 - η x) :=
      Real.sqrt_mul h0 _
    rw [sq]
    have : (Real.sqrt (η x) * Real.exp (-h x / 2) - Real.sqrt (1 - η x) * Real.exp (h x / 2)) ^ 2 =
        Real.sqrt (η x) ^ 2 * Real.exp (-h x / 2) ^ 2 + Real.sqrt (1 - η x) ^ 2 *
          Real.exp (h x / 2) ^ 2 - 2 * (Real.sqrt (η x) * Real.sqrt (1 - η x)) *
          (Real.exp (-h x / 2) * Real.exp (h x / 2)) := by ring
    rw [this, s1, s2, e1, e2, e3]
    ring
  have hcmp : ∀ x, (η x - 1 / (1 + Real.exp (-(2 * h x)))) ^ 2 ≤
      (Real.sqrt (η x) * Real.exp (-h x / 2) - Real.sqrt (1 - η x) * Real.exp (h x / 2)) ^ 2 := by
    intro x
    obtain ⟨h0, h1⟩ := hη x
    set a := Real.exp (h x) with ha
    set b := Real.exp (-h x) with hb
    set A := Real.sqrt (η x) * Real.exp (-h x / 2) with hA
    set B := Real.sqrt (1 - η x) * Real.exp (h x / 2) with hB
    have ha0 : 0 < a := Real.exp_pos _
    have hb0 : 0 < b := Real.exp_pos _
    have hab : a * b = 1 := by rw [ha, hb, ← Real.exp_add]; simp
    have hA2 : A ^ 2 = η x * b := by
      rw [hA, mul_pow, Real.sq_sqrt h0, ← Real.exp_nat_mul, hb]; congr 2; push_cast; ring
    have hB2 : B ^ 2 = (1 - η x) * a := by
      rw [hB, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul, ha]; congr 2; push_cast; ring
    have hq : 1 / (1 + Real.exp (-(2 * h x))) = a / (a + b) := by
      have e : Real.exp (-(2 * h x)) = b * b := by
        rw [hb, ← Real.exp_add]; congr 1; ring
      rw [e]
      field_simp
      nlinarith [hab]
    rw [hq]
    have hapb : 0 < a + b := by linarith
    have key : (η x - a / (a + b)) * (a + b) = A ^ 2 - B ^ 2 := by
      rw [hA2, hB2]; field_simp; ring
    have hAB : (A + B) ^ 2 ≤ (a + b) ^ 2 := by
      have h2 : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
      have h3 : 2 * (A ^ 2 + B ^ 2) ≤ 2 * (a + b) := by
        rw [hA2, hB2]; nlinarith
      have h4 : 2 ≤ a + b := by nlinarith [sq_nonneg (a - b)]
      nlinarith
    have hsq : (η x - a / (a + b)) ^ 2 * (a + b) ^ 2 = (A - B) ^ 2 * (A + B) ^ 2 := by
      rw [← mul_pow, key]; ring
    have hpos : 0 < (a + b) ^ 2 := by positivity
    have : (η x - a / (a + b)) ^ 2 * (a + b) ^ 2 ≤ (A - B) ^ 2 * (a + b) ^ 2 := by
      rw [hsq]; exact mul_le_mul_of_nonneg_left hAB (sq_nonneg _)
    exact le_of_mul_le_mul_right this hpos
  have hg_int : Integrable (fun x => 2 * Real.sqrt (η x * (1 - η x))) DX := by
    refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 2
      (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨h0, h1⟩ := hη x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : Real.sqrt (η x * (1 - η x)) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    linarith
  have hsq_int : Integrable (fun x => (η x - 1 / (1 + Real.exp (-(2 * h x)))) ^ 2) DX := by
    refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨h0, h1⟩ := hη x
    have p1 : 0 < 1 + Real.exp (-(2 * h x)) := by positivity
    have hq0 : 0 < 1 / (1 + Real.exp (-(2 * h x))) := by positivity
    have hq1 : 1 / (1 + Real.exp (-(2 * h x))) ≤ 1 := by
      rw [div_le_one p1]; linarith [Real.exp_pos (-(2 * h x))]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  unfold ExpectedPhiLoss
  rw [← integral_sub hh_int hg_int]
  refine integral_mono hsq_int (hh_int.sub hg_int) (fun x => ?_)
  simp only [Pi.sub_apply]
  rw [hpt x]
  exact hcmp x
