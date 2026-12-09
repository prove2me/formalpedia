-- Prove2me | solution 1 for Cao2026.lemma21_traces
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:04:21.146397+00:00
-- url     : https://prove2.me/submissions/cd22d8ea-5f2f-4060-89b6-b956ad2b7338

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib
open Cao2026

open Polynomial Matrix in
theorem solution :
    D4.trace = 6 / 5 ∧ (D4 ^ 2).trace = 117 / 50 ∧ (D4 ^ 3).trace = 81 / 125 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [D4, Matrix.trace, Fin.sum_univ_four]; norm_num
  · simp [D4, Matrix.trace, Fin.sum_univ_four, sq, Matrix.mul_apply]; norm_num
  · simp [D4, Matrix.trace, Fin.sum_univ_four, pow_succ, Matrix.mul_apply]; norm_num


