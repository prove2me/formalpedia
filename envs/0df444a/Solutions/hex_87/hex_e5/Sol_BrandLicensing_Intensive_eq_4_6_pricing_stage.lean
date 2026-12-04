-- Prove2me | solution 1 for BrandLicensing.Intensive.eq_4_6_pricing_stage
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:55:32.126192+00:00
-- url     : https://prove2.me/submissions/75b80355-c86f-4370-b26e-8fed15f02da4

import Mathlib
import Definitions.hex_a1.hex_3c.Def_BrandLicensing_Intensive_Model

open BrandLicensing.Intensive in
theorem solution (P : Params) (hP : P.Standing) (eC eE s : ℝ) :
    (∀ p, extProfitAt P eC eE s p ≤ piM P eC eE s) ∧
    extProfitAt P eC eE s (pM P eC eE s) = piM P eC eE s ∧
    (s ≤ eE + (1 - P.α) * eC →
      demand P eC eE (pM P eC eE s) = P.ρ * (eE + (1 - P.α) * eC - s) / 2) := by
  obtain ⟨-, -, -, -, hρ, -⟩ := hP
  unfold extProfitAt piM pM demand
  set A := eE + (1 - P.α) * eC with hA
  refine ⟨fun p => ?_, ?_, fun _ => by ring⟩
  · rcases le_or_gt p A with hp | hp
    · rw [max_eq_left (mul_nonneg hρ (by linarith))]
      rcases le_or_gt s A with hs | hs
      · rw [max_eq_left (by linarith)]
        nlinarith [mul_nonneg hρ (sq_nonneg (p - (A + s) / 2))]
      · rw [max_eq_right (by linarith)]
        nlinarith [mul_nonneg hρ (by linarith : (0:ℝ) ≤ A - p)]
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ (by linarith))]
      have : (0:ℝ) ≤ P.ρ * max (A - s) 0 ^ 2 / 4 := by positivity
      simpa using this
  · rcases le_or_gt s A with hs | hs
    · rw [max_eq_left (mul_nonneg hρ (by linarith)), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hρ (by linarith)),
        max_eq_right (by linarith)]
      ring
