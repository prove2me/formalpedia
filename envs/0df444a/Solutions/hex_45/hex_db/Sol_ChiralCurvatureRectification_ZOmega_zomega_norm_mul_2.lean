-- Prove2me | solution 2 for ChiralCurvatureRectification.ZOmega.zomega_norm_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:02:06.038865+00:00
-- url     : https://prove2.me/submissions/4e3b0740-332a-4d80-b52b-cc37909780fc

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (x y : ZOmega) :
    normSq (mul x y) = normSq x * normSq y ∧
    mul x (conj x) = ⟨normSq x, 0⟩ ∧
    normSq x ≥ 0 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  refine ⟨?_, ?_, ?_⟩
  · simp only [normSq, mul]; ring
  · simp only [normSq, mul, conj]; congr 1 <;> ring
  · simp only [normSq]; nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
