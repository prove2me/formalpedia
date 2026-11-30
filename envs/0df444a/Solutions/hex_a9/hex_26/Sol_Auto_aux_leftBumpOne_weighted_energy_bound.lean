-- Prove2me | solution 1 for Auto.aux_leftBumpOne_weighted_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:52:22.821131+00:00
-- url     : https://prove2.me/submissions/7146c92a-e19a-469b-96ef-5f866d3e0f8e

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(u v w C D P X Y : ℝ≥0∞)
    (hu0 : u ≠ 0) (hutop : u ≠ ∞) (hv0 : v ≠ 0) (hvtop : v ≠ ∞)
    (hweight : u⁻¹ ^ ((2 : ℝ)⁻¹) * v⁻¹ ^ ((2 : ℝ)⁻¹) = w)
    (hX : u * X ≤ 2 * C * P) (hY : v * Y ≤ 2 * D * P) :
    8 * X ^ ((2 : ℝ)⁻¹) * Y ^ ((2 : ℝ)⁻¹) ≤
      16 * w * C ^ ((2 : ℝ)⁻¹) * D ^ ((2 : ℝ)⁻¹) * P := by
  set h2 : ℝ := (2 : ℝ)⁻¹ with hh2
  have hX' : X ≤ u⁻¹ * (2 * C * P) := by
    calc X = u⁻¹ * (u * X) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hu0 hutop, one_mul]
      _ ≤ u⁻¹ * (2 * C * P) := by gcongr
  have hY' : Y ≤ v⁻¹ * (2 * D * P) := by
    calc Y = v⁻¹ * (v * Y) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hv0 hvtop, one_mul]
      _ ≤ v⁻¹ * (2 * D * P) := by gcongr
  have s : ∀ a b : ℝ≥0∞, (a * b) ^ h2 = a ^ h2 * b ^ h2 := fun a b =>
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num [hh2])
  have hpos : (0 : ℝ) ≤ h2 := by norm_num [hh2]
  have h4 : (4 : ℝ≥0∞) ^ h2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num, ← ENNReal.rpow_mul]
    norm_num [hh2]
  have hP : (P ^ 2) ^ h2 = P := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num [hh2]
  calc 8 * X ^ h2 * Y ^ h2 ≤ 8 * (u⁻¹ * (2 * C * P)) ^ h2 * (v⁻¹ * (2 * D * P)) ^ h2 := by
        gcongr
    _ = 8 * (u⁻¹ ^ h2 * v⁻¹ ^ h2) * ((2 * C * P) ^ h2 * (2 * D * P) ^ h2) := by
        rw [s u⁻¹ (2 * C * P), s v⁻¹ (2 * D * P)]; ring
    _ = 8 * w * (((2 * C * P) * (2 * D * P)) ^ h2) := by rw [hweight, ← s (2 * C * P) (2 * D * P)]
    _ = 8 * w * ((4 * P ^ 2) * (C * D)) ^ h2 := by congr 2; ring
    _ = 16 * w * C ^ h2 * D ^ h2 * P := by
        rw [s (4 * P ^ 2) (C * D), s 4 (P ^ 2), s C D, h4, hP]; ring
