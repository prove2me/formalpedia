-- Prove2me | solution 3 for SZ.Slice.W_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:23.274315+00:00
-- url     : https://prove2.me/submissions/fc50d379-ead7-49aa-a44c-c7aeb6e74a2a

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
  | (try unfold S.W; try unfold S.val; try unfold S.pick; first | rfl | omega | ring | norm_num | simp_all | grind)
