-- Prove2me | solution 1 for errZ_basic_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T15:16:32.946913+00:00
-- url     : https://prove2.me/submissions/749ae57f-7b82-4758-8e37-3f7376314a43

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_b9.hex_b1.Def_Helfgott_ZetaConsts

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Topology
open Helfgott

theorem inv_one_sub_mono_d {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : 1 / (1 - a) ≤ 1 / (1 - b) := by
  have ha : 0 < 1 - b := by linarith
  have hb' : 0 < 1 - a := by linarith
  rw [div_le_div_iff₀ hb' ha]; linarith

theorem E2c_mono_book {B : ℝ → ℝ} {κ T0 EB' EA1 EA2 ρB ρ1 ρ2 : ℝ}
    (hZ : 0 ≤ Z3c B T0) (hc : 0 ≤ c3c κ T0) (hEA1 : 0 ≤ EA1) (hEA : EA1 ≤ EA2)
    (hρ10 : 0 ≤ ρ1) (hρ : ρ1 ≤ ρ2) (hρ2 : ρ2 < 1) :
    E2c B κ T0 EB' EA1 ρB ρ1 ≤ E2c B κ T0 EB' EA2 ρB ρ2 := by
  unfold E2c
  have h1 := inv_one_sub_mono_d hρ hρ2
  have h0 : 0 ≤ 1 / (1 - ρ1) := by rw [one_div]; exact inv_nonneg.2 (by linarith)
  have h2 : 1 / (1 - ρ1) ^ 2 ≤ 1 / (1 - ρ2) ^ 2 := by
    have := pow_le_pow_left₀ h0 h1 2
    rwa [div_pow, div_pow, one_pow] at this
  have hX : 2 * Z3c B T0 / (1 - ρ1) + 2 * c3c κ T0 / (1 - ρ1) ^ 2 ≤
      2 * Z3c B T0 / (1 - ρ2) + 2 * c3c κ T0 / (1 - ρ2) ^ 2 := by
    rw [div_eq_mul_one_div (2 * Z3c B T0), div_eq_mul_one_div (2 * c3c κ T0),
      div_eq_mul_one_div (2 * Z3c B T0) (1 - ρ2), div_eq_mul_one_div (2 * c3c κ T0) ((1 - ρ2) ^ 2)]
    gcongr
  have hX0 : 0 ≤ 2 * Z3c B T0 / (1 - ρ1) + 2 * c3c κ T0 / (1 - ρ1) ^ 2 := by
    have hq : 0 < 1 - ρ1 := by linarith
    have hq2 : 0 ≤ (1 - ρ1) ^ 2 := by positivity
    have hA : 0 ≤ 2 * Z3c B T0 / (1 - ρ1) := div_nonneg (by linarith) hq.le
    have hB : 0 ≤ 2 * c3c κ T0 / (1 - ρ1) ^ 2 := div_nonneg (by linarith) hq2
    linarith
  have := mul_le_mul hEA hX hX0 (hEA1.trans hEA)
  linarith

theorem Vzc_nonneg_book (δ : ℝ) : 0 ≤ Vzc δ := by
  unfold Vzc thetaD
  positivity

theorem errZc_nonneg_book {T0 δ x : ℝ} (hx : 0 < x)
    (hE2 : 0 ≤ E2c BPz2c 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ))
    (hE1 : 0 ≤ E1c BPz2c T0 (2 * π * 0.6647) (2 * π * 0.1707))
    (hZ3 : 0 ≤ Z3c BPz2c 0) : 0 ≤ errZc T0 δ x := by
  unfold errZc
  have := Vzc_nonneg_book δ
  positivity

theorem solution :
    (∀ (B : ℝ → ℝ) (κ T0 EB' EA1 EA2 ρB ρ1 ρ2 : ℝ),
      (0 ≤ Z3c B T0) → (0 ≤ c3c κ T0) → (0 ≤ EA1) → (EA1 ≤ EA2) →
      (0 ≤ ρ1) → (ρ1 ≤ ρ2) → (ρ2 < 1) →
      E2c B κ T0 EB' EA1 ρB ρ1 ≤ E2c B κ T0 EB' EA2 ρB ρ2) ∧
    (∀ δ : ℝ, 0 ≤ Vzc δ) ∧
    (∀ (T0 δ x : ℝ), 0 < x →
      0 ≤ E2c BPz2c 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) →
      0 ≤ E1c BPz2c T0 (2 * π * 0.6647) (2 * π * 0.1707) →
      0 ≤ Z3c BPz2c 0 → 0 ≤ errZc T0 δ x) := by
  refine ⟨fun B κ T0 EB' EA1 EA2 ρB ρ1 ρ2 h1 h2 h3 h4 h5 h6 h7 => ?_,
    Vzc_nonneg_book, fun T0 δ x hx h1 h2 h3 => ?_⟩
  · exact E2c_mono_book h1 h2 h3 h4 h5 h6 h7
  · exact errZc_nonneg_book hx h1 h2 h3
