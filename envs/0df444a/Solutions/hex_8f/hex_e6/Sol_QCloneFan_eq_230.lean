-- Prove2me | solution 1 for QCloneFan.eq_230
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:33.944186+00:00
-- url     : https://prove2.me/submissions/d7bec909-f0ff-4e18-9e36-c35d9c5c611a

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

theorem solution (d : ℕ) (hd : d.Prime) (v x : ℝ) (h : v ^ 2 + ((d : ℝ) ^ 2 - 1) * x ^ 2 = 1) :
    let xp : ℝ := (v + (d - 2) * x + (1 - d) * x) / d
    let yp : ℝ := (v - 2 * x + x) / d
    let vp : ℝ := (v + 2 * (d - 1) * x + (d - 1) ^ 2 * x) / d
    v ^ 2 + (d - 1) * x ^ 2 = 1 - d * (d - 1) * x ^ 2 ∧
    xp = (v - x) / d ∧ yp = (v - x) / d ∧ vp = (v + ((d : ℝ) ^ 2 - 1) * x) / d ∧
    vp ^ 2 + (d - 1) * xp ^ 2 = 1 - d * (d - 1) * xp ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h
  · ring
  · ring
  · ring
  · have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
    field_simp
    linear_combination (d : ℝ) ^ 2 * h
