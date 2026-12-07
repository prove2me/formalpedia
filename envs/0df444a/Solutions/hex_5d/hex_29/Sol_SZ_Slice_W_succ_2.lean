-- Prove2me | solution 2 for SZ.Slice.W_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:47:54.774239+00:00
-- url     : https://prove2.me/submissions/8dc49790-bd3e-4304-9875-07d8b7c66371

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_d1.hex_28.Def_SZ_Slice
set_option autoImplicit false
open SZ
open Filter Topology
open SZ.Slice
variable (S : Slice)
theorem solution (w₀ : ℝ) (k : ℕ) :
    S.W w₀ (k + 1) = (S.m : ℝ) * (S.W w₀ k - S.val (S.pick (S.W w₀ k))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
