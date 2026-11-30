-- Prove2me | solution 1 for MarkovScattering.MollerChain.nonneg_iff
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:25:26.167303+00:00
-- url     : https://prove2.me/submissions/174ad7e7-2e8a-42ca-a03d-32bb7f8b6064

import Definitions.hex_33.hex_b3.Def_MarkovScattering_MollerKernel
open MarkovScattering.MollerChain MarkovScattering.MollerChain.State
private theorem ratio_eq (y1 y2 : ℝ) (h : y1 + y2 ≠ 0) :
    y1 / (y1 + y2) = (y1 * (y1 + y2)) / (y1 + y2) ^ 2 := by
  field_simp

theorem solution (y1 y2 : ℝ) (h : y1 + y2 ≠ 0) :
    (∀ x y, 0 ≤ Q y1 y2 x y) ↔ 0 ≤ y1 * y2 := by
  have hC : 0 < (y1 + y2) ^ 2 := by positivity
  have e1 : y1 / (y1 + y2) = (y1 * (y1 + y2)) / (y1 + y2) ^ 2 := ratio_eq y1 y2 h
  have e2 : y2 / (y1 + y2) = (y2 * (y1 + y2)) / (y1 + y2) ^ 2 := by
    have := ratio_eq y2 y1 (by rwa [add_comm])
    rwa [add_comm y2 y1] at this
  constructor
  · intro H
    have a1 := H word1 empty
    have a2 := H word2 empty
    simp only [Q] at a1 a2
    have b1 : 0 ≤ y1 / (y1 + y2) := by
      have : y1 / (2 * (y1 + y2)) = (y1 / (y1 + y2)) / 2 := by field_simp
      linarith
    have b2 : 0 ≤ y2 / (y1 + y2) := by
      have : y2 / (2 * (y1 + y2)) = (y2 / (y1 + y2)) / 2 := by field_simp
      linarith
    have : y1 * y2 = (y1 / (y1 + y2)) * (y2 / (y1 + y2)) * (y1 + y2) ^ 2 := by
      field_simp
    rw [this]; positivity
  · intro hy x y
    have n1 : 0 ≤ y1 / (y1 + y2) := by
      rw [e1]; apply div_nonneg _ hC.le; nlinarith
    have n2 : 0 ≤ y2 / (y1 + y2) := by
      rw [e2]; apply div_nonneg _ hC.le; nlinarith
    have s : y1 / (y1 + y2) + y2 / (y1 + y2) = 1 := by field_simp
    have f1 : y1 / (2 * (y1 + y2)) = (y1 / (y1 + y2)) / 2 := by field_simp
    have f2 : y2 / (2 * (y1 + y2)) = (y2 / (y1 + y2)) / 2 := by field_simp
    cases x <;> cases y <;> simp only [Q, f1, f2]
    <;> linarith
