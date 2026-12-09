-- Prove2me | solution 1 for Helfgott.sum_window_sqrt_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T10:14:21.620398+00:00
-- url     : https://prove2.me/submissions/e5e7cc2e-2c81-4fbd-b377-4e13fab0e71d

import Mathlib
import Theorems.hex_ed.hex_20.Thm_Helfgott_norm_le_sobolev_book
import Theorems.hex_af.hex_e6.Thm_Helfgott_sum_window_le_book
import Theorems.hex_25.hex_15.Thm_Helfgott_intervalIntegral_norm_le_sqrt_book
open Complex MeasureTheory Set Filter
open scoped Real

theorem solution {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ}
    (hh : 0 < h) (hT0 : 0 ≤ T0) (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z)
    {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hintf : Integrable fun t => ‖f t‖ ^ 2) (hintf' : Integrable fun t => ‖f' t‖ ^ 2)
    (hfA : ∫ t, ‖f t‖ ^ 2 ≤ A) (hfB : ∫ t, ‖f' t‖ ^ 2 ≤ B) :
    ∑ u ∈ S, m u * ‖f u.im‖ ≤ Z * ((1 / h) * √(A * (2 * (J * h))) + √(B * (2 * (J * h)))) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  have hJh : 0 < (J : ℝ) * h := by linarith
  have h1 := Helfgott.sum_window_le_book m hm hh J hJ hS hZ0 hZ hf hf'
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hZ0
  have e : (J : ℝ) * h - -(J * h) = 2 * (J * h) := by ring
  have hi1 := Helfgott.intervalIntegral_norm_le_sqrt_book hfc hintf hA hfA
    (a := -(J * h)) (b := J * h) (by linarith)
  have hi2 := Helfgott.intervalIntegral_norm_le_sqrt_book hf' hintf' hB hfB
    (a := -(J * h)) (b := J * h) (by linarith)
  rw [e] at hi1 hi2
  have h2 := mul_le_mul_of_nonneg_left hi1 (by positivity : (0:ℝ) ≤ 1 / h)
  linarith
