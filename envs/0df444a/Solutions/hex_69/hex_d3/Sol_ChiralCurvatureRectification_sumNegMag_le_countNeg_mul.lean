-- Prove2me | solution 1 for ChiralCurvatureRectification.sumNegMag_le_countNeg_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:00:08.774562+00:00
-- url     : https://prove2.me/submissions/8edb930f-2364-4c01-a5de-a9ca01d69291

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (M : Int)
    (hlb : ∀ x ∈ L, -M ≤ x) :
    sumNegMag L ≤ (countNeg L : Int) * M := by
  induction L with
  | nil => simp [sumNegMag, countNeg]
  | cons y ys ih =>
    have h1 := hlb y (by simp)
    have := ih (fun x hx => hlb x (by simp [hx]))
    simp only [sumNegMag, countNeg]
    push_cast
    split_ifs <;> nlinarith
