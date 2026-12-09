-- Prove2me | solution 1 for Hsu2026.ex1_sensitivity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:38:56.791214+00:00
-- url     : https://prove2.me/submissions/cfc3d546-2d6f-417c-a699-eb6b757ef75d

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

theorem solution (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    rowDist (ex1Chain ![1 - h, 0, h]) (ex1Chain ![1, 0, 0]) / l1norm (![1 - h, 0, h] - ![1, 0, 0])
        = 1 / (2 * Real.sqrt h) ∧
      l1norm (chainMap ex1Chain ![1 - h, 0, h] - chainMap ex1Chain ![1, 0, 0]) /
          l1norm (![1 - h, 0, h] - ![1, 0, 0]) = (1 - h) / (2 * Real.sqrt h) := by
  set r := Real.sqrt h with hr
  have r0 : 0 < r := Real.sqrt_pos.mpr h0
  have rr : r ^ 2 = h := Real.sq_sqrt h0.le
  have hl1 : l1norm (![1 - h, 0, h] - ![1, 0, 0]) = 2 * h := by
    simp [l1norm, Fin.sum_univ_three, abs_of_pos h0]
    ring
  have rows : ∀ i, l1norm (ex1Chain ![1 - h, 0, h] i - ex1Chain ![1, 0, 0] i) =
      if i = 2 then 0 else r := by
    intro i
    fin_cases i
    · simp only [l1norm, ex1Chain, ex1Mat, Fin.sum_univ_three, Pi.sub_apply]
      simp [← hr]
      have e1 : (1 + r) / 4 - 4⁻¹ = r / 4 := by ring
      have e2 : (1 - r) / 2 - 2⁻¹ = -(r / 2) := by ring
      rw [e1, e2, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      ring
    · simp only [l1norm, ex1Chain, ex1Mat, Fin.sum_univ_three, Pi.sub_apply]
      simp [← hr]
      have e1 : (1 - r) / 4 - 4⁻¹ = -(r / 4) := by ring
      have e2 : (1 + r) / 2 - 2⁻¹ = r / 2 := by ring
      rw [e1, e2, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      ring
    · simp [l1norm, ex1Chain, ex1Mat, Fin.sum_univ_three]
  have hrd : rowDist (ex1Chain ![1 - h, 0, h]) (ex1Chain ![1, 0, 0]) = r := by
    unfold rowDist
    apply le_antisymm
    · apply ciSup_le
      intro i
      rw [rows i]
      split_ifs <;> linarith
    · have := le_ciSup (f := fun i => l1norm (ex1Chain ![1 - h, 0, h] i - ex1Chain ![1, 0, 0] i))
        (Set.finite_range _).bddAbove 0
      rw [rows 0] at this
      simpa using this
  have hT : l1norm (chainMap ex1Chain ![1 - h, 0, h] - chainMap ex1Chain ![1, 0, 0]) =
      r * (1 - h) := by
    simp only [l1norm, chainMap, ex1Chain, ex1Mat, Fin.sum_univ_three, Pi.sub_apply,
      Matrix.vecMul, dotProduct]
    simp [← hr]
    have e1 : (1 - h) * ((1 + r) / 4) + h * 4⁻¹ - 4⁻¹ = r * (1 - h) / 4 := by ring
    have e2 : (1 - h) * ((1 - r) / 2) + h * 2⁻¹ - 2⁻¹ = -(r * (1 - h) / 2) := by ring
    have hp : 0 < r * (1 - h) := mul_pos r0 (by linarith)
    rw [e1, e2, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    ring
  rw [hl1, hrd, hT, ← rr]
  constructor
  · field_simp
  · field_simp
