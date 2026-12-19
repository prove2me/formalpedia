-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_diag_band
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:35:11.564195+00:00
-- url     : https://prove2.me/submissions/e58698aa-df6d-4d8c-838f-4a0c7a8d8c7a

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
universe u
namespace PriorAgnosticAgg

theorem RegGen_diag_band_aux (f : ℝ → ℝ → ℝ) (h : RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal)) (x : ℝ)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) : min (1 / 2) (2 * x - 1 / 2) ≤ f x x ∧ f x x ≤ max (1 / 2) (2 * x - 1 / 2) := by
  obtain ⟨-, h2⟩ := RegGen_ge_diag.{u} f x hx
  have h3 := le_trans h2 h
  have h4 : (f x x - x) ^ 2 + x * (1 - x) ≤ 1 / 4 := EReal.coe_le_coe_iff.1 h3
  have h5 : (f x x - x) ^ 2 ≤ (x - 1 / 2) ^ 2 := by nlinarith
  have h6 : |f x x - x| ≤ |x - 1 / 2| := sq_le_sq.1 h5
  rcases le_total x (1 / 2) with hx2 | hx2
  · rw [abs_of_nonpos (by linarith : x - 1 / 2 ≤ 0)] at h6
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    obtain ⟨h7, h8⟩ := abs_le.1 h6
    constructor <;> linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - 1 / 2)] at h6
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    obtain ⟨h7, h8⟩ := abs_le.1 h6
    constructor <;> linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (h : RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal)) (x : ℝ)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) : min (1 / 2) (2 * x - 1 / 2) ≤ f x x ∧ f x x ≤ max (1 / 2) (2 * x - 1 / 2) :=
  RegGen_diag_band_aux f h x hx
