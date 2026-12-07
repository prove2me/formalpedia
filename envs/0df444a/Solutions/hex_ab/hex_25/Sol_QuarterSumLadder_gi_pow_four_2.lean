-- Prove2me | solution 2 for QuarterSumLadder.gi_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:41.168601+00:00
-- url     : https://prove2.me/submissions/7831f5ff-8685-4aee-8aea-8f851b50642e

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_0d.hex_15.Def_QuarterSumLadder_Basic
set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
theorem solution : gi ^ 4 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
