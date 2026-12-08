-- Prove2me | solution 3 for SZ.coverState_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:24.000984+00:00
-- url     : https://prove2.me/submissions/58a4736a-5003-4fd1-8c6b-0ea121dbafa7

import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_49.hex_5a.Def_SZ_CoverGame
set_option autoImplicit false
open SZ
open Filter Topology
theorem solution (k : ℕ) :
    coverState (k + 1) = (3 * ((coverState k).1 - digitA k), 3 * ((coverState k).2 - digitB k)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coverState; try unfold digitA; try unfold digitB; first | rfl | omega | ring | norm_num | simp_all | grind)
