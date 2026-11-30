-- Prove2me | solution 1 for NullConeGravity.matched_corner_common_boost_cancels
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:56:09.308555+00:00
-- url     : https://prove2.me/submissions/abb09992-6cf0-45ea-8c89-0e4222e54ad3

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory

theorem solution {L R : Type*} [MeasurableSpace L] [MeasurableSpace R]
    (μL : Measure L) (μR : Measure R) (Y : L ≃ᵐ R) (hY : MeasurePreserving Y μL μR)
    (κL : L → ℝ) (κR : R → ℝ) (matched : (fun y => κR (Y y)) =ᵐ[μL] κL)
    (charge : Integrable κL μL) (δL χ : L → ℝ) (δR : R → ℝ)
    (left : Integrable (fun y => κL y * δL y) μL)
    (right : Integrable (fun y => κL y * δR (Y y)) μL)
    (shift : Integrable (fun y => κL y * χ y) μL) :
    Integrable κR μR ∧
    (∫ z, κR z ∂μR) = (∫ y, κL y ∂μL) ∧
    (∫ z, κR z * (δR z + χ (Y.symm z)) ∂μR) -
      (∫ y, κL y * (δL y + χ y) ∂μL) =
      ∫ y, κL y * (δR (Y y) - δL y) ∂μL := by
  refine ⟨(hY.integrable_comp_emb Y.measurableEmbedding).1 (charge.congr matched.symm), ?_, ?_⟩
  · rw [← hY.integral_comp' κR]
    exact integral_congr_ae matched
  · have changeRight : (∫ z, κR z * (δR z + χ (Y.symm z)) ∂μR) =
        (∫ y, κL y * (δR (Y y) + χ y) ∂μL) := by
      rw [← hY.integral_comp' (fun z => κR z * (δR z + χ (Y.symm z)))]
      apply integral_congr_ae
      filter_upwards [matched] with y hy
      simp [hy]
    rw [changeRight]
    simp only [mul_add]
    rw [integral_add right shift, integral_add left shift]
    simp only [mul_sub]
    rw [integral_sub right left]
    ring
