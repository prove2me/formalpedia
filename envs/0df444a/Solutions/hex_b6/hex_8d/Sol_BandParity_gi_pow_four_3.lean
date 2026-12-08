-- Prove2me | solution 3 for BandParity.gi_pow_four
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:33.190373+00:00
-- url     : https://prove2.me/submissions/72ac2025-1ed9-429f-a9ba-5b12e4ff3dbd

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_60.hex_c5.Def_BandParity_Basic
set_option autoImplicit true
@[expose] public section
public section
open BandParity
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
