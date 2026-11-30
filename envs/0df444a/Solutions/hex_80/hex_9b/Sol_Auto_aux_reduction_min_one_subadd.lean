-- Prove2me | solution 1 for Auto.aux_reduction_min_one_subadd
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:35:44.399507+00:00
-- url     : https://prove2.me/submissions/0b1681e4-a586-4fe6-92da-992c2de1d6d6

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  simp only [min_def]
  split_ifs <;> linarith
