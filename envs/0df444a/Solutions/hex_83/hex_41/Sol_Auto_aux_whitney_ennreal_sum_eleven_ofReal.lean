-- Prove2me | solution 1 for Auto.aux_whitney_ennreal_sum_eleven_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:09.302568+00:00
-- url     : https://prove2.me/submissions/52863ea6-1e09-4ab5-9d7f-413478a1650b

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(C : ℝ) :
    (∑ _ : Fin 11, ENNReal.ofReal C) = ENNReal.ofReal (11 * C) := by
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
