-- Prove2me | solution 2 for SZ.coverState_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:21.551036+00:00
-- url     : https://prove2.me/submissions/a1121a88-88e4-4783-80ee-09aaa6b65a03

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
