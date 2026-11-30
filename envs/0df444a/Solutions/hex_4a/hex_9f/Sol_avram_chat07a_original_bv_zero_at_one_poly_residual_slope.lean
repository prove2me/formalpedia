-- Prove2me | solution 1 for avram_chat07a_original_bv_zero_at_one_poly_residual_slope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T08:07:10.0722+00:00
-- url     : https://prove2.me/submissions/a00e42c3-6b6d-4bc2-a504-ae743df7eb0d

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_5b.hex_2d.Thm_AvramDividend_Classical_avram_wave5_04c_endpoint_zero_poly_as_exponential_primitive
import Theorems.hex_9c.hex_21.Thm_AvramDividend_Classical_avram_wave5_04c_actual_bv_zero_poly_primitive_right_slope
import Theorems.hex_4c.hex_84.Thm_AvramDividend_Classical_avram_wave5_04c_actual_bv_zero_poly_primitive_levy_integral
import Theorems.hex_28.hex_aa.Thm_AvramDividend_Classical_avram_wave5_04c_integrable_signed_negative_jump_tail_DCT
import Theorems.hex_5f.hex_f8.Thm_AvramDividend_Classical_boundedVariation_full_negative_jump_increment_integrable
import Theorems.hex_69.hex_1b.Thm_AvramDividend_Classical_avram_wave5_04c_actual_bv_residual_normalized_tail_uniform_vanish
import Theorems.hex_4b.hex_96.Thm_AvramDividend_Classical_avram_wave5_04c_actual_C1_joint_residual_levy_poly_choice
import Theorems.hex_34.hex_9d.Thm_AvramDividend_Classical_avram_wave5_04c_actual_BV_original_residual_poly_error_normalized
import Theorems.hex_74.hex_1b.Thm_AvramDividend_Classical_avram_wave5_04c_actual_bv_residual_normalized_mean_le_two_terminal_mean
import Theorems.hex_ae.hex_a8.Thm_AvramDividend_Classical_avram_wave5_04c_actual_BV_endpoint_poly_levy_integrable
import Theorems.hex_e6.hex_1e.Thm_AvramDividend_Classical_bv_exponential_jump_integrable
import Theorems.hex_2f.hex_3e.Thm_AvramDividend_Classical_avram_wave5_04c_signed_payoff_BV_Levy_L1_error_transfer
import Theorems.hex_c9.hex_c0.Thm_AvramDividend_Classical_avram_wave5_04c_actual_bv_global_C1_lipschitz_transition_integrable_upto_one
import Theorems.hex_30.hex_b2.Thm_AvramDividend_Classical_avram_wave5_04c_actual_bv_poly_residual_primitive_integrable
import Theorems.hex_f0.hex_a8.Thm_AvramDividend_Classical_avram_wave5_04c_original_C1_source_drift_expectation_right_slope
import Theorems.hex_c8.hex_ba.Thm_AvramDividend_Classical_boundedVariation_generator_physical_drift_representation
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal BigOperators
open AvramDividend.Classical
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (Q : Polynomial ℝ) (hQ : Polynomial.eval 1 Q = 0) :
    Tendsto (fun h : ℝ =>
      h⁻¹ * (∫ ω, Polynomial.eval
        (Real.exp (-((Real.toNNReal h : ℝ) * X.drift -
          X.X (Real.toNNReal h) ω))) Q ∂P))
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (∫ y in Iio (0 : ℝ),
        Polynomial.eval (Real.exp y) Q ∂X.ν)) := by
  obtain ⟨p, hp, hPrim⟩ :=
    avram_wave5_04c_endpoint_zero_poly_as_exponential_primitive Q hQ
  have hlim :=
    avram_wave5_04c_actual_bv_zero_poly_primitive_right_slope X hBV p hp
  have hint :=
    avram_wave5_04c_actual_bv_zero_poly_primitive_levy_integral X hBV p hp
  have hJump :
      (∫ y in Iio (0 : ℝ), Polynomial.eval (Real.exp y) Q ∂X.ν) =
      (∫ y in Iio (0 : ℝ),
        (∫ r in (0 : ℝ)..(-y),
          Polynomial.eval (Real.exp (-r)) p) ∂X.ν) := by
    apply integral_congr_ae
    filter_upwards [] with y
    simpa only [neg_neg] using (hPrim (-y)).symm
  rw [← hint] at hlim
  rw [← hJump] at hlim
  convert hlim using 1
  funext h
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  exact (hPrim ((Real.toNNReal h : ℝ) * X.drift -
    X.X (Real.toNNReal h) ω)).symm
