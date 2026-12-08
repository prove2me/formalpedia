-- Prove2me | solution 3 for RamanujanNested.rollUp_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:01.46929+00:00
-- url     : https://prove2.me/submissions/bf9e168f-0fee-4885-88d6-f46f5f91f291

module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
set_option autoImplicit true
@[expose] public section
open RamanujanNested
theorem solution (a : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    rollUp a T (n + 1) = Real.sqrt (1 + a 1 * rollUp (fun k => a (k + 1)) T n) := by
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
  | (try unfold rollUp; try unfold Real.sqrt; first | rfl | omega | ring | norm_num | simp_all | grind)
