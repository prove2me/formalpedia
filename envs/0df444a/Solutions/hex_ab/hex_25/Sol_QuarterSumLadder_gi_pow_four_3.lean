-- Prove2me | solution 3 for QuarterSumLadder.gi_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:35.161573+00:00
-- url     : https://prove2.me/submissions/ffc003ab-f0d8-43db-ace1-4e60fe569dea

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
