-- Prove2me | solution 3 for NemytskiiLebesgue.realLIE_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:44:33.287164+00:00
-- url     : https://prove2.me/submissions/1a6556d0-1836-48d5-a654-86737f0eb497

module
public import Definitions.hex_c1.hex_4a.Def_LeanPool_NemytskiiLebesgue_Basic
public import Definitions.hex_80.hex_ed.Def_LeanPool_NemytskiiLebesgue_RealIso
set_option autoImplicit true
@[expose] public section
public section
open NemytskiiLebesgue
open scoped NemytskiiLebesgue
open MeasureTheory
open scoped ENNReal
theorem solution (c s : ℝ) : realLIE (c * s) = c • realLIE s := by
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
  | (try unfold realLIE; first | rfl | ring | abel | norm_num | simp_all | grind)
