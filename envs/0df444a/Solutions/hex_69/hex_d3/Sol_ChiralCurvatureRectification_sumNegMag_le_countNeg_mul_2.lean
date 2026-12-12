-- Prove2me | solution 2 for ChiralCurvatureRectification.sumNegMag_le_countNeg_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:03:49.118773+00:00
-- url     : https://prove2.me/submissions/12147f7d-8bf7-442c-99bd-202e4d6077d6

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (L : List Int) (M : Int)
    (hlb : ∀ x ∈ L, -M ≤ x) :
    sumNegMag L ≤ (countNeg L : Int) * M := by
  induction L with
  | nil => simp [sumNegMag, countNeg]
  | cons x xs ih =>
    have hx : -M ≤ x := hlb x (by simp)
    have hxs : sumNegMag xs ≤ (countNeg xs : Int) * M := ih (fun y hy => hlb y (by simp [hy]))
    simp only [sumNegMag, countNeg, Int.natCast_add]
    split
    · grind
    · grind
