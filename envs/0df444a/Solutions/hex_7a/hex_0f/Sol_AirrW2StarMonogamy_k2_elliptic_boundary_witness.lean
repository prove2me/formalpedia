-- Prove2me | solution 1 for AirrW2StarMonogamy.k2_elliptic_boundary_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:54:24.862812+00:00
-- url     : https://prove2.me/submissions/a3d38c19-c024-4681-a68a-e242ccd9c38d

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Definitions.hex_1c.hex_dd.Def_AirrW2StarMonogamy

open Finset
open AirrW2StarMonogamy

theorem solution :
    InStarMonogamyBody (fun j : Fin 2 => if j.val = 0 then (1 : ℝ) else 1 / 4) := by
  constructor
  · intro j; by_cases h : j.val = 0 <;> simp [h] <;> norm_num
  · refine ⟨1 / 2, by norm_num, ?_⟩
    rw [Fin.sum_univ_two]
    have h1 : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp [h1, h4]
    norm_num
