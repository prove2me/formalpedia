-- Prove2me | solution 1 for ColomboGeneralK2.Odd.boehm_E2_algA
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:21:36.270957+00:00
-- url     : https://prove2.me/submissions/251a35de-dd4e-4c40-aa06-95ef9a9e95bb

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(b c τ x : ℝ) (hbc : b - c ≠ 0) (hτc : τ - c ≠ 0) :
    (b - x) / (b - c) = (τ - x) / (τ - c) + (b - τ) / (b - c) * ((x - c) / (τ - c)) := by
  field_simp
  ring
