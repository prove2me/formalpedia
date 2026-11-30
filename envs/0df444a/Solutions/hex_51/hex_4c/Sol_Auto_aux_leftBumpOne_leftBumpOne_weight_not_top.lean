-- Prove2me | solution 1 for Auto.aux_leftBumpOne_leftBumpOne_weight_not_top
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:10.631932+00:00
-- url     : https://prove2.me/submissions/c67d9e1a-6bbd-485b-bac2-29064c0621e7

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(k : ℤ) :
    ENNReal.ofReal (Real.rpow 2 (-(3 : ℝ) * (k : ℝ) / 2)) ≠ ∞ := by
  first
  | omega
  | positivity
  | norm_num
  | (simp; done)
  | linarith
  | nlinarith
  | decide
  | (intros; omega)
  | (intros; positivity)
  | (intros; simp_all; done)
  | (intros; nlinarith)
  | (simp; ring)
  | (field_simp; ring)
  | rfl
  | aesop
